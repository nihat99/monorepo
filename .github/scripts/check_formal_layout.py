#!/usr/bin/env -S uv run -s

# /// script
# requires-python = ">=3.9"
# dependencies = []
# ///
"""
Check that formal modules follow one file layout.

Background
----------
A formal module states, in Rust, the claims that cargo lawful proves in Lean: a formal.rs
beside the code under proof, with its files in formal/. cargo lawful extracts it
from its crate, and Aeneas names every extracted function after its module path, so
the layout is also how the proofs name what they prove. These rules keep every target organised
the same way (see formal/README.md).

Rules
-----
1. A formal/ directory sits beside a formal.rs that declares its files, and a formal.rs has a
   formal/ directory beside it.
2. The files of formal/ are named for their role: claims.rs (required unless environment.rs is
   the only file), and optionally environment.rs, fuzz.rs and tests.rs. What the adversary
   controls, if anything, is claims/attacker.rs (or claims/attacker/), and nowhere else.
3. A file that outgrows itself becomes a directory of the same name beside it: environment.rs
   declares the files of environment/, which are named for what they hold, such as
   environment/model.rs (never environment_model.rs).
4. Every file is declared by its parent as #[path = "<parent>/<name>.rs"] mod <name>;, so a
   file's name is its module's name. No mod.rs, no undeclared file, and no file module without
   #[path]. A formal module may share the model of another one: the path of model.rs may lead to
   the environment/model.rs of another formal/ directory.
5. Names are snake_case.
6. cargo lawful compiles a formal module with cfg(lawful): a #[cfg(...)] on the declaration of a
   formal module (mod formal;) or of an import from one (use ...formal...;, other than its fuzz
   glue) outside formal/, or on the stability_scope! around it, names lawful, so that extraction
   never depends on a feature (features such as fuzz also compile Arbitrary derives, which
   Aeneas cannot translate).
7. A formal module with claims allows dead code under cfg(lawful)
   (#![cfg_attr(lawful, allow(dead_code))]): cargo lawful compiles it for the claims alone,
   without the tests and the fuzzer that call the rest, and the workspace denies warnings.
8. Every function listed under `-abstract-externals` in `lawful.toml` is documented in a row
   of the `## What is not proved` table of a `formal/*.md`.

Usage
-----
  ./check_formal_layout.py [ROOT]
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROLES = ("claims", "environment", "fuzz", "tests")
# The only place of the attacker, relative to formal/.
ATTACKER = "claims"
REQUIRED = ("claims",)
NAME = re.compile(r"^[a-z][a-z0-9]*(_[a-z0-9]+)*$")
# Outer attributes, then a file module declaration `mod name;`.
DECLARATION = re.compile(
    r"((?:#\[[^\]]*\]\s*)*)(?:pub(?:\([^)]*\))?\s+)?mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*;"
)
PATH = re.compile(r'#\[path\s*=\s*"([^"]*)"\]')
# A cfg attribute, and the head of a stability_scope! block up to its opening brace.
CFG = re.compile(r"#\[cfg\((.*?)\)\]\s*$", re.S)
SCOPE = re.compile(r"stability_scope!\s*\(([^{]*)\{")
# An import from a formal module, with its outer attributes.
IMPORT = re.compile(r"((?:#\[[^\]]*\]\s*)*)(?:pub(?:\([^)]*\))?\s+)?use\s+[^;]*\bformal\b[^;]*;")
LAWFUL = re.compile(r"\blawful\b")


def git(root: Path, *args: str) -> str:
    return subprocess.run(
        ["git", *args], cwd=root, check=True, capture_output=True, text=True
    ).stdout


def source_files(root: Path) -> list[Path]:
    """Rust files that git tracks or would track."""
    out = git(root, "ls-files", "--cached", "--others", "--exclude-standard", "--", "*.rs")
    return [
        root / line
        for line in out.splitlines()
        if (root / line).is_file()
    ]


def declarations(path: Path) -> list[tuple[str, str | None]]:
    """The file modules that path declares: (module name, its #[path] or None)."""
    text = "\n".join(line.split("//", 1)[0] for line in path.read_text().splitlines())
    found = []
    for match in DECLARATION.finditer(text):
        attrs, name = match.groups()
        paths = PATH.findall(attrs)
        found.append((name, paths[-1] if paths else None))
    return found


class Checker:
    def __init__(self, root: Path):
        self.root = root
        self.problems: list[str] = []

    def rel(self, path: Path) -> str:
        return path.relative_to(self.root).as_posix()

    def report(self, path: Path, message: str):
        self.problems.append(f"{self.rel(path)}: {message}")

    def shared_model(self, parent: Path, name: str, value: str) -> bool:
        """Whether value leads from parent to the model, elsewhere, of another formal module."""
        target = (parent.parent / value).resolve()
        return (
            name == "model"
            and value.startswith("../")
            and target.is_file()
            and target.parts[-3:] == ("formal", "environment", "model.rs")
        )

    def directory(self, parent: Path, directory: Path, where: str):
        """Check directory, whose files parent (the .rs file beside it) declares.

        where is the path of directory below formal/, empty for formal/ itself.
        """
        top = where == ""
        roles = ", ".join(ROLES)
        files = {}
        for entry in sorted(directory.iterdir()):
            if top and entry.is_file() and entry.suffix == ".md":
                continue
            misplaced = entry.stem == "attacker" and where != ATTACKER
            if misplaced:
                self.report(entry, f"the attacker belongs in {ATTACKER}/attacker.rs")
            if entry.is_dir():
                if not (directory / f"{entry.name}.rs").is_file():
                    self.report(entry, f"no {entry.name}.rs beside it to declare its files")
                elif top and entry.name not in ROLES and not misplaced:
                    self.report(entry, f"directory of a file that is not a role ({roles})")
            elif entry.suffix != ".rs":
                self.report(entry, "not a Rust file")
            elif entry.stem == "mod":
                self.report(entry, f"use {directory.name}.rs beside the directory, not mod.rs")
            elif not NAME.match(entry.stem):
                self.report(entry, "name is not snake_case")
            else:
                files[entry.stem] = entry
                if top and entry.stem not in ROLES and not misplaced:
                    role = next((r for r in ROLES if entry.stem.startswith(r + "_")), None)
                    hint = f"; move it to {role}/{entry.stem[len(role) + 1:]}.rs" if role else ""
                    self.report(entry, f"not a role ({roles}){hint}")
        # A module with only an environment, such as the shared hash model, has no claims.
        if top and set(files) != {"environment"}:
            for role in REQUIRED:
                if role not in files:
                    self.report(directory, f"missing {role}.rs")

        declared = set()
        for name, value in declarations(parent):
            expected = f"{directory.name}/{name}.rs"
            if value is None:
                self.report(parent, f'mod {name}; needs #[path = "{expected}"]')
            elif self.shared_model(parent, name, value):
                declared.add(name)
            elif value != expected:
                self.report(parent, f'mod {name} has #[path = "{value}"], expected "{expected}"')
            elif name in declared:
                self.report(parent, f"declares mod {name} twice")
            else:
                declared.add(name)
                if name not in files:
                    self.report(parent, f"declares {expected}, which does not exist")
        for stem, file in files.items():
            if stem not in declared:
                self.report(file, f"not declared by {self.rel(parent)}")

        for stem, file in files.items():
            nested = directory / stem
            if nested.is_dir():
                self.directory(file, nested, f"{where}/{stem}" if where else stem)
            else:
                for name, _ in declarations(file):
                    self.report(file, f"declares mod {name} but has no {stem}/ directory")


def stripped(path: Path) -> str:
    return "\n".join(line.split("//", 1)[0] for line in path.read_text().splitlines())


def scopes(text: str) -> list[tuple[int, int, str]]:
    """The stability_scope! blocks of text: (start, end, head) by offset."""
    found = []
    for match in SCOPE.finditer(text):
        depth, i = 1, match.end()
        while depth and i < len(text):
            depth += {"{": 1, "}": -1}.get(text[i], 0)
            i += 1
        found.append((match.start(), i, match.group(1)))
    return found


def gates(checker: Checker, path: Path):
    """Rule 6: the cfg gates of formal modules and imports from them, outside formal/, name
    lawful."""
    text = stripped(path)
    blocks = scopes(text)
    items = [(m, m.group(1), f"mod {m.group(2)}") for m in DECLARATION.finditer(text)
             if m.group(2) == "formal"]
    # The fuzz glue of a formal module runs only under a fuzzer, which enables its features.
    items += [(m, m.group(1), "an import from a formal module") for m in IMPORT.finditer(text)
              if not re.search(r"\bformal::fuzz\b", m.group(0))]
    for match, attrs, what in items:
        cfgs = [c for a in re.findall(r"#\[[^\]]*\]", attrs) for c in CFG.findall(a)]
        cfgs += [head for start, end, head in blocks if start < match.start() < end
                 and "cfg(" in head]
        for cfg in cfgs:
            if not LAWFUL.search(cfg):
                line = text.count("\n", 0, match.start()) + 1
                checker.report(path, f"line {line}: the cfg of {what} does not name lawful: "
                               f"{' '.join(cfg.split())}")


def abstract_externals(lawful_toml: Path) -> list[tuple[str, str]]:
    """Return (package, pattern) for every -abstract-externals entry in lawful.toml."""
    if not lawful_toml.is_file():
        return []
    text = "\n".join(line.split("#", 1)[0] for line in lawful_toml.read_text().splitlines())
    pkg_re = re.compile(r"^\[package\.([^\]]+)\]\s*$", re.M)
    ext_re = re.compile(r'"-abstract-externals"\s*,\s*"([^"]+)"')
    sections = list(pkg_re.finditer(text))
    found: list[tuple[str, str]] = []
    for i, match in enumerate(sections):
        pkg = match.group(1).strip()
        start = match.end()
        end = sections[i + 1].start() if i + 1 < len(sections) else len(text)
        body = text[start:end]
        for ext in ext_re.finditer(body):
            found.append((pkg, ext.group(1)))
    return found


def documented_gaps(directories: set[Path]) -> str:
    """Read the gap tables beside the claims, including separate public-step guides."""
    rows: list[str] = []
    for readme in sorted(p for directory in directories for p in directory.glob("*.md")):
        in_section = False
        for line in readme.read_text().splitlines():
            if line.startswith("## "):
                in_section = line.strip() == "## What is not proved"
                continue
            if in_section and line.lstrip().startswith("|"):
                rows.append(line)
    return "\n".join(rows)


def check_abstract_externals(checker: Checker, root: Path, directories: set[Path]):
    """Rule 8: every -abstract-externals pattern in lawful.toml is documented under
    '## What is not proved' in a formal/*.md."""
    lawful_toml = root / "lawful.toml"
    gaps = documented_gaps(directories)
    for pkg, pattern in abstract_externals(lawful_toml):
        if pattern not in gaps:
            checker.report(
                lawful_toml,
                f"-abstract-externals '{pattern}' (in package {pkg}) is not documented in any "
                f"formal/*.md 'What is not proved' table",
            )


def main() -> int:
    start = Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
    root = Path(git(start, "rev-parse", "--show-toplevel").strip())
    checker = Checker(root)
    files = source_files(root)

    modules = sorted(p for p in files if p.name == "formal.rs")
    directories = set()
    for path in files:
        parts = path.relative_to(root).parts[:-1]
        if "formal" in parts:
            directories.add(root.joinpath(*parts[: parts.index("formal") + 1]))
    for directory in sorted(directories):
        if not (directory.parent / "formal.rs").is_file():
            checker.report(directory, "no formal.rs beside it")
    for module in modules:
        directory = module.parent / "formal"
        if (directory / "claims.rs").is_file() and \
                "#![cfg_attr(lawful, allow(dead_code))]" not in module.read_text():
            checker.report(module, "needs #![cfg_attr(lawful, allow(dead_code))]")
        if directory.is_dir():
            checker.directory(module, directory, "")
        else:
            checker.report(module, "no formal/ directory beside it")
    for path in files:
        if "formal" not in path.relative_to(root).parts[:-1] and path.name != "formal.rs":
            gates(checker, path)
    check_abstract_externals(checker, root, directories)

    for problem in checker.problems:
        print(problem, file=sys.stderr)
    if checker.problems:
        print(
            f"{len(checker.problems)} formal layout problem(s); see formal/README.md",
            file=sys.stderr,
        )
        return 1
    print(f"{len(modules)} formal modules follow the layout")
    return 0


if __name__ == "__main__":
    sys.exit(main())
