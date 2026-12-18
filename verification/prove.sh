#!/bin/sh
# Extract verification/TARGET again (into the Cargo target directory, extract.sh) and build its
# Lean proofs against that extraction, failing on any error or `sorry`.
#
# Usage: prove.sh TARGET [LAKE_TARGET...]
#   LAKE_TARGET  build only these Lean targets, for example CommonwareSake.Kex.
set -eu
target=${1:?usage: prove.sh TARGET [LAKE_TARGET...]}
shift
here=$(cd "$(dirname "$0")" && pwd)
"$here/extract.sh" "$target"
cd "$here/$target/lean"

mkdir -p .lake
rm -f .lake/build.failed
{ lake build "$@" 2>&1 || echo "$?" >.lake/build.failed; } | tee .lake/build.log
if [ -e .lake/build.failed ]; then
  echo "The Lean build failed." >&2
  exit 1
fi
if grep -q 'declaration uses .sorry' .lake/build.log; then
  echo "A proof uses sorry." >&2
  exit 1
fi
