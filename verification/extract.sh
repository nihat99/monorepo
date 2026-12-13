#!/bin/sh
# Extract the verification crate verification/TARGET, which compiles production's files under proof
# and the formal modules that state the claims, to Lean with Charon and Aeneas. Writes
# verification/TARGET/lean/LIB/Gen/{Types,Funs}.lean, where LIB is the target's Lean library.
#
# Usage: extract.sh TARGET [PIPELINE], for example extract.sh merkle.
#
# A target with a file `pipeline` (merkle) extracts by one of two pipelines, PIPELINE or the one
# that file names, and writes LIB/Gen/Pipeline.lean, which imports the proofs specific to it
# (LIB/SurfaceStock.lean or LIB/SurfaceProduction.lean):
#
#   stock       the verification crate, compiled with `--cfg formal_stock`, which mounts the
#               trusted copy of what the claims call of production's API (see its src/lib.rs).
#   production  commonware-storage itself, from the modules and Cargo options that the file
#               production.args lists, with its own target directory.
#
# CHARON and AENEAS name the binaries. By default they come from the hax tool cache: Charon from
# `cargo hax tools install charon@nightly-2026.10.31`, and Aeneas from the release build-f45e8f5 of
# the commonware-trusted-reductions branch of https://github.com/vicsn/aeneas, which the hax
# installer does not list. Install that release (on Linux, take aeneas-linux-x86_64.tar.gz or
# aeneas-linux-aarch64.tar.gz) with
#
#   dir=${XDG_CACHE_HOME:-$HOME/.cache}/hax/tools/aeneas/build-f45e8f5
#   mkdir -p "$dir"
#   gh release download build-f45e8f5 -R vicsn/aeneas -p aeneas-macos-aarch64.tar.gz -O - |
#     tar xz -C "$dir"
#
# Any Charon and Aeneas of those versions work.
set -eu
target=${1:?usage: extract.sh TARGET [PIPELINE]}
cd "$(dirname "$0")/$target"
pipeline=${2:-}
if [ -z "$pipeline" ] && [ -f pipeline ]; then
  pipeline=$(cat pipeline)
fi
lib=$(sed -n '/^\[\[lean_lib\]\]/,$ s/^name = "\(.*\)"/\1/p' lean/lakefile.toml)
tools_dir=${XDG_CACHE_HOME:-"$HOME/.cache"}/hax/tools
charon=${CHARON:-"$tools_dir/charon/nightly-2026.10.31/charon"}
aeneas=${AENEAS:-"$tools_dir/aeneas/build-f45e8f5/aeneas"}

mkdir -p target/llbc
llbc_dir=$(cd target/llbc && pwd)
stage=$(mktemp -d "$llbc_dir/extract.XXXXXX")
trap 'rm -rf "$stage"' EXIT
llbc="$stage/$target.llbc"
case $pipeline in
  "")
    "$charon" cargo --preset=aeneas --dest-file "$llbc" -- --locked --lib
    ;;
  stock)
    RUSTFLAGS="--cfg formal_stock" "$charon" cargo --preset=aeneas --dest-file "$llbc" -- \
      --locked --lib
    ;;
  production)
    # shellcheck disable=SC2046 # the file holds one option per word
    set -- $(cat production.args)
    target_dir="$(pwd)/target/charon"
    (cd ../.. && CARGO_TARGET_DIR="$target_dir" "$charon" cargo --preset=aeneas --dest-file "$llbc" "$@")
    ;;
  *)
    echo "unknown pipeline $pipeline: expected stock or production" >&2
    exit 1
    ;;
esac

"$aeneas" -backend lean -split-files -loops-to-rec -extra-includes CommonwareVerification.Prelude \
  -dest "$stage" -subdir "$lib/Gen" "$llbc"
mkdir -p "lean/$lib/Gen"
for name in Types Funs; do
  cp "$stage/$lib/Gen/$name.lean" "lean/$lib/Gen/$name.lean"
done
case $pipeline in
  stock) proofs=SurfaceStock ;;
  production) proofs=SurfaceProduction ;;
  *) proofs= ;;
esac
if [ -n "$proofs" ]; then
  printf -- '-- Written by verification/extract.sh: the proofs specific to the %s pipeline.\nmodule\n\npublic import %s.%s\n' \
    "$pipeline" "$lib" "$proofs" >"lean/$lib/Gen/Pipeline.lean"
fi
