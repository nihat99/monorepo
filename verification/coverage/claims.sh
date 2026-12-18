#!/bin/sh
# Write the #claim_coverage output of the verification target TARGET to TSV: every extracted
# function each of its claims reaches. cargo lawful checks merkle and qmdb (commonware-storage) and
# parallel (commonware-parallel), so their extraction is in its Lean project, target/lawful/lean,
# which `cargo lawful extract -p <package>` assembles; the other targets have theirs in
# verification/TARGET/lean.
#
# Usage: claims.sh TARGET TSV
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
target=${1:?usage: claims.sh TARGET TSV}
tsv=${2:?usage: claims.sh TARGET TSV}
case "$target" in
merkle | qmdb | parallel)
  case "$target" in
  parallel) lib=CommonwareParallel ;;
  *) lib=CommonwareStorage ;;
  esac
  (cd "${CARGO_TARGET_DIR:-$root/target}/lawful/lean" &&
    lake build -q LawfulCheck.Coverage "$lib.Gen.Funs" &&
    lake env lean "$root/verification/coverage/$target.lean" >"$tsv")
  ;;
*)
  (cd "$root/verification/$target/lean" && lake build -q CommonwareVerification.Coverage &&
    lake env lean "../../coverage/$target.lean" >"$tsv")
  ;;
esac
