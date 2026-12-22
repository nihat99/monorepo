#!/bin/sh
# Write the #claim_coverage output of the verification target TARGET to TSV: every extracted
# function each of its claims reaches, from the extraction in cargo lawful's Lean project,
# target/lawful/lean, which `cargo lawful extract` assembles for the packages it is given.
#
# Usage: claims.sh TARGET TSV
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
target=${1:?usage: claims.sh TARGET TSV}
tsv=${2:?usage: claims.sh TARGET TSV}
# The Lean library of the package whose claims the target holds.
case "$target" in
merkle | qmdb) lib=CommonwareStorage ;;
sake | reed_solomon) lib=CommonwareCryptography ;;
coding) lib=CommonwareCoding ;;
parallel) lib=CommonwareParallel ;;
*) echo "claims.sh: unknown target $target" >&2 && exit 1 ;;
esac
(cd "${CARGO_TARGET_DIR:-$root/target}/lawful/lean" &&
  lake build -q LawfulCheck.Coverage "$lib.Gen.Funs" &&
  lake env lean "$root/verification/coverage/$target.lean" >"$tsv")
