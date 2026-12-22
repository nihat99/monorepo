#!/usr/bin/env python3
"""Check that every public function in the scope of formal/unproved.toml has a claim or an entry there.

What a claim calls, or runs a model proved to match, is read from its generated line
`/// Link to production: ...`, which `cargo lawful coverage --check` compares with the extraction. What is public is read from rustdoc,
with the default features. This check runs neither Charon, Aeneas nor Lean.

A claim that calls a function does not have to state everything about it: what it leaves out belongs
in a [[partial]] entry, which this script can not derive.
"""

import collections
import json
import os
import re
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CONFIG = "formal/unproved.toml"
# Implementations of these traits are left out: they are derived or only format a value.
SKIPPED_TRAITS = {
    "Clone", "Debug", "Default", "Display", "Drop", "Eq", "Error", "From", "Hash", "Ord",
    "PartialEq", "PartialOrd",
}


def crate_of(path):
    """The package that holds `path`, and its crate name."""
    directory = ROOT / path
    while not (directory / "Cargo.toml").is_file():
        directory = directory.parent
    name = tomllib.loads((directory / "Cargo.toml").read_text())["package"]["name"]
    return name, name.replace("-", "_")


def rustdoc(package, crate):
    target = ROOT / "target/formal-public"
    env = dict(os.environ, RUSTC_BOOTSTRAP=crate)
    env["RUSTDOCFLAGS"] = (env.get("RUSTDOCFLAGS", "--cfg commonware_stability_WIP")
                           + " -Z unstable-options --output-format json --cap-lints warn")
    subprocess.run(["cargo", "doc", "--quiet", "--locked", "--lib", "--no-deps", "-p", package,
                    "--target-dir", target], cwd=ROOT, env=env, check=True)
    return json.loads((target / "doc" / f"{crate}.json").read_text())


def type_name(ty, paths):
    if "resolved_path" in ty:
        path = paths.get(str(ty["resolved_path"]["id"]), {}).get("path")
        return path[-1] if path else ty["resolved_path"]["path"].split("::")[-1]
    if "borrowed_ref" in ty:
        return type_name(ty["borrowed_ref"]["type"], paths)
    return ty.get("generic", "?")


def module_paths(doc):
    """The shortest path from the crate root of each documented item, through re-exports."""
    index, out = doc["index"], {}
    queue = collections.deque([(str(doc["root"]), ())])
    while queue:
        key, path = queue.popleft()
        if key in out or key not in index:
            continue
        out[key] = path
        for child in index[key]["inner"].get("module", {}).get("items", []):
            item = index.get(str(child), {})
            use = item.get("inner", {}).get("use")
            if use is None:
                queue.append((str(child), (*path, item.get("name"))))
            elif use["id"] is not None and use["is_glob"]:
                glob = index.get(str(use["id"]), {}).get("inner", {}).get("module", {})
                for nested in glob.get("items", []):
                    queue.append((str(nested), (*path, index.get(str(nested), {}).get("name"))))
            elif use["id"] is not None:
                queue.append((str(use["id"]), (*path, use["name"])))
    return out


def public_functions(doc, scope):
    """The functions with a body that rustdoc documents in the files of `scope`, named as
    `cargo lawful coverage` names them."""
    index, paths, modules, owner = doc["index"], doc["paths"], module_paths(doc), {}
    for item in index.values():
        inner = item["inner"]
        if "impl" in inner:
            imp = inner["impl"]
            if imp["is_synthetic"] or imp["blanket_impl"] is not None:
                continue
            trait = imp["trait"]["path"].split("::")[-1] if imp["trait"] else None
            ty = type_name(imp["for"], paths)
            for child in imp["items"]:
                owner[str(child)] = (f"<{ty} as {trait}>" if trait else ty, trait)
        elif "trait" in inner:
            for child in inner["trait"]["items"]:
                owner[str(child)] = (item["name"], None)
    out = set()
    for key, item in index.items():
        function = item["inner"].get("function")
        if item["crate_id"] != 0 or not function or not function["has_body"] or not item["span"]:
            continue
        file = item["span"]["filename"]
        if not any(file == s or file.startswith(s.rstrip("/") + "/") for s in scope):
            continue
        if key in owner:
            if owner[key][1] in SKIPPED_TRAITS:
                continue
            out.add(f"{owner[key][0]}::{item['name']}")
        else:
            out.add("::".join(modules.get(key, (item["name"],))))
    return out


def called(crate_dir):
    """What the claims of a crate call: function -> claims."""
    out = collections.defaultdict(set)
    for path in sorted(crate_dir.glob("src/**/formal/claims.rs")):
        entry = None
        for line in path.read_text().splitlines():
            if match := re.match(r"\s*/// Link to production: (.*)$", line):
                # A model that only tests compare with a function does not cover it.
                parts = [p for p in match[1].split("; ") if p.startswith("calls ") or " proved (" in p]
                entry = [name for part in parts
                         for name in re.findall(r"`([^`]+)`", re.sub(r" proved \([^)]*\)", "", part))]
            elif (match := re.match(r"\s*pub(?:\([^)]*\))? fn (\w+)", line)) and entry is not None:
                for function in entry:
                    out[function].add(match[1])
                entry = None
    return out


def main():
    config = tomllib.loads((ROOT / CONFIG).read_text())
    errors, machine = [], {"arm64": "aarch64", "AMD64": "x86_64"}.get(os.uname().machine, os.uname().machine)
    scopes = collections.defaultdict(list)
    for path in config["scope"]:
        if not (ROOT / path).exists():
            sys.exit(f"{CONFIG}: no {path}")
        scopes[crate_of(path)].append(path)
    entries = {"unproved": collections.defaultdict(dict), "partial": collections.defaultdict(dict)}
    for kind, listed in entries.items():
        for group in config.get(kind, []):
            if not group.get("reason") or not group.get("functions"):
                sys.exit(f"{CONFIG}: a [[{kind}]] entry needs a reason and functions")
            for function in group["functions"]:
                if any(function in e[group["crate"]] for e in entries.values()):
                    errors.append(f"{function} of {group['crate']} is listed twice")
                listed[group["crate"]][function] = group
    totals = collections.Counter()
    for (package, crate), scope in sorted(scopes.items()):
        public = public_functions(rustdoc(package, crate), scope)
        claims = called(ROOT / scope[0].split("/src/")[0])
        unproved, partial = entries["unproved"].pop(crate, {}), entries["partial"].pop(crate, {})
        for function in sorted(public - set(claims) - set(unproved)):
            errors.append(f"{crate}: no claim calls {function}: prove one, or list it in [[unproved]]")
        for function in sorted(set(unproved) & set(claims)):
            errors.append(f"{crate}: {function} is unproved, but {', '.join(sorted(claims[function]))} calls it")
        for function in sorted(set(partial) - set(claims)):
            errors.append(f"{crate}: {function} is partial, but no claim calls it")
        for function, group in sorted({**unproved, **partial}.items()):
            if function not in public and group.get("arch", machine) == machine:
                errors.append(f"{crate}: {function} is listed, but is not public in the scope")
        proved = public & set(claims)
        totals.update(proved=len(proved - set(partial)), partial=len(proved & set(partial)),
                      unproved=len(public - set(claims)))
        print(f"{crate}: {len(public)} public functions in scope, claims call {len(proved)} "
              f"({len(proved & set(partial))} in part), {len(public - set(claims))} have none")
    for kind, rest in entries.items():
        errors.extend(f"{crate}: [[{kind}]] lists a crate without a scope" for crate in rest)
    for error in errors:
        print(f"{CONFIG}: {error}", file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
