#!/usr/bin/env python3
"""Check that every formal claim calls a public library function of production.

Inputs:
  --claims       TARGET=TSV pairs: the #claim_coverage output of verification/TARGET, which lists
                 every extracted function each claim reaches and the functions each of them calls
  --rustdoc      rustdoc JSON of each crate of the repository whose functions a claim may call
  --exceptions   the claims allowed to call no public library function
  --refinements  optional proven refinement bridges linking a formal model function to a public
                 library function

A claim's production frontier is what the claim and its plumbing reach first outside the formal
modules: starting from the claim, the walk goes through every function defined in a formal module
(formal.rs or formal/) whose role (trusted.py) is not an assumption, so the claims, terms and
inputs, the environment's harness and extract, and any other formal file, and stops at the first
function defined anywhere else. It neither enters nor counts a function of an assumption, the
attacker (claims/attacker.rs, claims/attacker/) or the model (environment/model, the shared
hash model environment.rs): what only the model calls is what the model assumes, not what the
claim runs. A public library
function is a function, method or trait method that downstream users of its crate can call: one
that rustdoc documents for the crate, with its default features, so reachable through public
paths from the crate root (re-exports included, `#[doc(hidden)]` items excluded), including the
methods of the trait implementations it documents. A frontier function is matched to rustdoc by
file, name and lines.

A claim passes if its frontier holds a public library function (directly or through a proved
refinement bridge in --refinements). A claim that does not is an error unless the exceptions file
lists it. A listed exception that passes or does not exist is an error too.

With --write, the script writes a generated `/// Public entrypoint: ...` line into each claim's
doc comment (immediately before `/// Depends ...`, matching trusted.py). With --check, it fails
if any claim's `/// Public entrypoint:` line is missing or stale.

The script prints, for every claim, the public library functions its frontier holds, and writes
the same as TSV with --tsv.
"""

import argparse
import collections
import json
import os
import re
import sys

# trusted.py classifies the files of a formal module; python3 -I leaves this directory off the path.
# Importing it writes no __pycache__ into the repository.
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trusted import GROUPS, MARKER as DEPENDS_MARKER, ROOT, is_formal, repo_path, role  # noqa: E402

# The roles whose functions the walk to the frontier neither enters nor counts.
ASSUMPTIONS = GROUPS["assumptions"]
ENTRYPOINT_MARKER = re.compile(r"^(\s*)/// Public entrypoint:")


def crate_of(path):
    """The crate (as rustdoc names it) of the repository file `path`, from its Cargo.toml."""
    manifest = os.path.join(ROOT, path.split("/", 1)[0], "Cargo.toml")
    if not os.path.exists(manifest):
        return None
    match = re.search(r'^name\s*=\s*"([^"]+)"', open(manifest).read(), re.M)
    return match.group(1).replace("-", "_") if match else None


def type_name(ty, paths):
    """The name of a type as rustdoc gives it, without its module."""
    if isinstance(ty, dict):
        if "resolved_path" in ty:
            resolved = ty["resolved_path"]
            path = paths.get(str(resolved.get("id")), {}).get("path")
            return path[-1] if path else resolved["path"].split("::")[-1]
        if "borrowed_ref" in ty:
            return type_name(ty["borrowed_ref"]["type"], paths)
        if "generic" in ty:
            return ty["generic"]
    return "?"


def public_paths(doc):
    """For each item rustdoc documents, a path from the crate root, through modules and re-exports."""
    index = doc["index"]
    out = {}
    queue = collections.deque([(str(doc["root"]), ())])
    while queue:
        key, path = queue.popleft()
        if key in out or key not in index:
            continue
        out[key] = path
        inner = index[key]["inner"]
        if "module" not in inner:
            continue
        for child in inner["module"]["items"]:
            item = index.get(str(child), {})
            use = item.get("inner", {}).get("use")
            if use is None:
                queue.append((str(child), (*path, item.get("name"))))
            elif use["id"] is not None and use["is_glob"]:
                module = index.get(str(use["id"]), {}).get("inner", {}).get("module", {})
                for grandchild in module.get("items", []):
                    name = index.get(str(grandchild), {}).get("name")
                    queue.append((str(grandchild), (*path, name)))
            elif use["id"] is not None:
                queue.append((str(use["id"]), (*path, use["name"])))
    return out


def strip(path):
    """A Rust path without its generic arguments, as a tuple of segments."""
    depth, out = 0, ""
    for c in path:
        depth += {"<": 1, ">": -1}.get(c, 0)
        if depth == 0 and c != ">":
            out += c
    return tuple(out.strip().split("::"))


class Crate:
    """What downstream users of a crate can call, from its rustdoc JSON."""

    def __init__(self, doc):
        index, paths = doc["index"], doc["paths"]
        reachable = public_paths(doc)
        # Types and traits by their definition paths: those of this crate that rustdoc documents,
        # and every trait of another crate.
        self.types = set()
        self.traits = set()
        for key, entry in paths.items():
            if entry["crate_id"] != 0:
                if entry["kind"] == "trait":
                    self.traits.add(tuple(entry["path"]))
            elif key in index and entry["kind"] in ("struct", "enum", "union"):
                self.types.add(tuple(entry["path"]))
            elif key in index and entry["kind"] == "trait":
                self.traits.add(tuple(entry["path"]))
        owner = {}
        for item in index.values():
            inner = item["inner"]
            if "impl" in inner:
                imp = inner["impl"]
                if imp["is_synthetic"] or imp["blanket_impl"] is not None:
                    continue
                ty = type_name(imp["for"], paths)
                trait = imp["trait"]["path"].split("::")[-1] if imp["trait"] else None
                for child in imp["items"]:
                    owner[str(child)] = (f"<{ty} as {trait}>" if trait else ty, trait)
            elif "trait" in inner:
                for child in inner["trait"]["items"]:
                    owner[str(child)] = (item["name"], None)
        # The functions rustdoc documents, by file: (first line, last line, name, display name).
        self.functions = collections.defaultdict(list)
        for key, item in index.items():
            if item["crate_id"] != 0 or "function" not in item["inner"] or not item.get("span"):
                continue
            if key in owner:
                # No caller can call Drop::drop.
                if owner[key][1] == "Drop":
                    continue
                name = f"{owner[key][0]}::{item['name']}"
            else:
                name = "::".join(reachable.get(key, (item["name"],)))
            span = item["span"]
            self.functions[span["filename"]].append(
                (span["begin"][0], span["end"][0], item["name"], name)
            )

    def find(self, function):
        """The display name of the public function that `function` is, or None."""
        rust, path, lo, hi, _ = function
        # Aeneas writes a method of a trait implementation as a::{impl Trait<..> for Type<..>}::m.
        impl = re.fullmatch(r"(.*)::\{impl (.*)\}::(\w+)", rust)
        name = impl.group(3) if impl else rust.split("::")[-1]
        for begin, end, item, display in self.functions.get(path, []):
            if item == name and begin <= hi and end >= lo:
                return display
        # rustdoc leaves out the implementations of a type defined in a private module even when
        # a public type alias names it, so a method of a trait implementation is also public when
        # rustdoc documents both its type and its trait.
        if impl and name != "drop":
            header, depth = impl.group(2), 0
            for i, c in enumerate(header):
                depth += {"<": 1, ">": -1}.get(c, 0)
                if depth == 0 and header.startswith(" for ", i):
                    trait, ty = strip(header[:i]), strip(header[i + 5 :])
                    if trait in self.traits and ty in self.types:
                        return f"<{'::'.join(ty[-2:])} as {'::'.join(trait[-2:])}>::{name}"
                    break
        return None


def read_claims(pairs):
    """For each (target, claim): its file, its Lean name and, by Lean name, what it reaches."""
    claims = {}
    for pair in pairs:
        target, tsv = pair.split("=", 1)
        for row in open(tsv):
            fields = row.rstrip("\n").split("\t")
            if len(fields) != 7:
                continue
            claim, lean, rust, file, lo, hi, calls = fields
            path = repo_path(target, file)
            # #claim_coverage prints each claim before what it reaches.
            if rust.endswith(f"::claims::{claim}") and path and is_formal(path):
                if (target, claim) in claims:
                    sys.exit(f"{tsv}: {claim} appears twice")
                claims[(target, claim)] = (path, lean, {})
            if (target, claim) not in claims:
                sys.exit(f"{tsv}: a row of {claim} precedes the claim's own row")
            claims[(target, claim)][2][lean] = (rust, path, int(lo), int(hi), calls.split())
    return claims


def frontier(root, reached):
    """The functions outside the formal modules that `root` reaches first, through formal ones
    other than the assumptions (attacker and model)."""
    seen, stack, out = {root}, [root], []
    while stack:
        for callee in reached[stack.pop()][4]:
            if callee in seen:
                continue
            seen.add(callee)
            path = reached[callee][1]
            if path and is_formal(path):
                if role(path) not in ASSUMPTIONS:
                    stack.append(callee)
            else:
                out.append(reached[callee])
    return out


def doc_line(indent, found, reason):
    """The generated `/// Public entrypoint: ...` line for a claim."""
    if found:
        items = []
        for entry in sorted(found):
            if " (via " in entry and entry.endswith(")"):
                pub, ref = entry[:-1].split(" (via ", 1)
                items.append(f"`{pub}` (via `{ref}`)")
            else:
                items.append(f"`{entry}`")
        return f"{indent}/// Public entrypoint: {', '.join(items)}.\n"
    if reason is not None:
        return f"{indent}/// Public entrypoint: none ({reason}).\n"
    return f"{indent}/// Public entrypoint: none.\n"


def update(path, claim, found, reason, write):
    """Set the claim's `/// Public entrypoint:` doc line; returns whether it already matched."""
    full = os.path.join(ROOT, path)
    text = open(full).readlines()
    sig = re.compile(rf"^\s*(pub(\([^)]*\))?\s+)?fn {re.escape(claim)}\b")
    starts = [i for i, line in enumerate(text) if sig.match(line)]
    if len(starts) != 1:
        sys.exit(f"{path}: expected one definition of {claim}, found {len(starts)}")
    fn_i = starts[0]
    end = fn_i
    while end > 0 and text[end - 1].lstrip().startswith("#["):
        end -= 1
    start = end
    while start > 0 and text[start - 1].lstrip().startswith("///"):
        start -= 1
    if start == end:
        sys.exit(f"{path}: {claim} has no doc comment")
    indent = re.match(r"^\s*", text[end - 1]).group(0)
    line = doc_line(indent, found, reason)
    # Place before `/// Depends ...` if present, otherwise at the end of the doc comment.
    insert_at = end - 1 if DEPENDS_MARKER.match(text[end - 1]) else end
    existing = [i for i in range(start, insert_at) if ENTRYPOINT_MARKER.match(text[i])]
    if existing:
        ep_start = existing[0]
        if ep_start == insert_at - 1 and text[ep_start] == line:
            return True
        text[ep_start:insert_at] = [line]
    else:
        text.insert(insert_at, line)
    if write:
        open(full, "w").writelines(text)
    return False


def read_exceptions(path):
    """(target, claim) -> reason, from the lines `target claim reason`."""
    out = {}
    for number, line in enumerate(open(path), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(None, 2)
        if len(parts) != 3:
            sys.exit(f"{path}:{number}: expected 'target claim reason'")
        if (parts[0], parts[1]) in out:
            sys.exit(f"{path}:{number}: {parts[0]} {parts[1]} is listed twice")
        out[(parts[0], parts[1])] = parts[2]
    return out


def read_refinements(path):
    """List of (target, ref_claim, model_fn, pub_display) from `target claim model public`."""
    out = []
    if not path:
        return out
    for number, line in enumerate(open(path), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) != 4:
            sys.exit(f"{path}:{number}: expected 'target refinement_claim model_function public_function'")
        out.append(tuple(parts))
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--claims", nargs="+", required=True, metavar="TARGET=TSV")
    parser.add_argument("--rustdoc", nargs="+", required=True, metavar="JSON")
    parser.add_argument("--exceptions", required=True)
    parser.add_argument("--refinements", help="proven refinement bridges linking model functions to public functions")
    parser.add_argument("--tsv", help="write each claim's public functions here")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="update each claim's Public entrypoint doc line")
    mode.add_argument("--check", action="store_true", help="fail if any claim's Public entrypoint doc line is stale")
    args = parser.parse_args()

    public = {}
    for path in args.rustdoc:
        doc = json.load(open(path))
        public[doc["index"][str(doc["root"])]["name"]] = Crate(doc)
    claims = read_claims(args.claims)
    exceptions = read_exceptions(args.exceptions)
    refinements = read_refinements(args.refinements)
    errors, rows = [], []

    direct_public = {}
    for (target, claim), (path, root, reached) in sorted(claims.items()):
        found = set()
        for function in frontier(root, reached):
            file = function[1]
            if file is None:
                continue
            crate = crate_of(file)
            if crate not in public:
                errors.append(f"{target} {claim}: calls {function[0]} of {file}, whose crate "
                              f"{crate} has no rustdoc (add it to coverage/public.sh)")
                continue
            display = public[crate].find(function)
            if display:
                found.add(display)
        direct_public[(target, claim)] = found

    bridges = collections.defaultdict(lambda: collections.defaultdict(list))
    for target, ref_claim, model_fn, pub_display in refinements:
        if (target, ref_claim) not in claims:
            errors.append(f"{target} {ref_claim}: listed as a refinement bridge, but there is no such claim")
            continue
        if pub_display not in direct_public[(target, ref_claim)]:
            errors.append(f"{target} {ref_claim}: refinement bridge claims {pub_display}, "
                          f"but frontier calls {sorted(direct_public[(target, ref_claim)])}")
            continue
        reached_rust = {"::".join(strip(f[0])) for f in claims[(target, ref_claim)][2].values()}
        if model_fn not in reached_rust:
            errors.append(f"{target} {ref_claim}: refinement bridge names {model_fn}, "
                          "which the claim does not reach")
            continue
        bridges[target][model_fn].append((pub_display, ref_claim))

    print("Public library functions each claim calls first, past the formal modules.")
    for (target, claim), (path, root, reached) in sorted(claims.items()):
        found = set(direct_public[(target, claim)])
        if not found and target in bridges:
            for function in reached.values():
                for pub_display, ref_claim in bridges[target].get("::".join(strip(function[0])), ()):
                    found.add(f"{pub_display} (via {ref_claim})")
        reason = exceptions.get((target, claim))
        if found:
            result = ", ".join(sorted(found))
            if reason is not None:
                errors.append(f"{target} {claim}: listed as an exception, but calls {result}")
        elif reason is None:
            result = "NONE"
            errors.append(f"{target} {claim}: calls no public library function; frontier: "
                          + ", ".join(sorted(f[0] for f in frontier(root, reached))))
        else:
            result = f"exception: {reason}"
        if (args.write or args.check) and (found or reason is not None):
            if not update(path, claim, found, reason, args.write):
                if args.check:
                    errors.append(f"{target} {claim}: stale Public entrypoint doc line in {path} (run public.sh --write)")
        rows.append((target, claim, result))
        print(f"{target:<13} {claim:<42} {'exception' if reason and not found else result}")
    for target, claim in sorted(set(exceptions) - set(claims)):
        errors.append(f"{target} {claim}: listed as an exception, but there is no such claim")
    if args.tsv:
        with open(args.tsv, "w") as out:
            for row in rows:
                out.write("\t".join(row) + "\n")
    calling = sum(1 for row in rows if not row[2].startswith(("exception", "NONE")))
    print(f"{len(rows)} claims: {calling} call a public library function, "
          f"{len(rows) - calling} do not")
    for error in errors:
        print(f"error: {error}")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
