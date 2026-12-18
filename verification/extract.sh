#!/bin/sh
# Extract the verification target verification/TARGET, the production code under proof and the
# formal modules that state the claims, to Lean with Charon and Aeneas. Writes
# target/verification/TARGET/LIB/Gen/{Types,Funs}.lean in the repository's Cargo target directory,
# where LIB is the target's Lean library: the extraction is derived, so it is never committed.
# The target's lakefile builds it as the library Gen, from there.
#
# Usage: extract.sh TARGET, for example extract.sh sake. The targets of commonware-storage (merkle
# and qmdb) and commonware-parallel (parallel) are checked with cargo lawful instead (lawful.toml
# at the repository root).
#
# A target is extracted from one of two crates:
#
#   its crate   verification/TARGET/Cargo.toml, which compiles production's files under proof and
#               the formal modules unchanged (sake, coding, reed_solomon);
#   production  a target with a file production.args (sake_public) is extracted from
#               the production crate itself, compiled with `--cfg lawful`, from the
#               arguments that file lists one per line, with its own target directory. extract.sh
#               also writes LIB/Gen/{Types,Funs}External.lean, which declare the standard library
#               items that Aeneas neither extracts nor models. Such a target may also have a file
#               release, naming the release of the fork that extracts it, and a file aeneas.args,
#               with more options of Aeneas, one per line.
#
# CHARON and AENEAS name the binaries. By default they come from the hax tool cache: for a crate
# target, Charon from `cargo hax tools install charon@nightly-2026.10.31` and Aeneas from the
# release build-f45e8f5 of the commonware-trusted-reductions branch of
# https://github.com/vicsn/aeneas; for a production target, both from the release build-c9b289a
# of its commonware-production-merkle branch, which bundles the Charon of the
# commonware-hide-traits branch of https://github.com/vicsn/charon (c831a61c), unless the target's
# file release names another (sake_public: build-20db1d0 of the commonware-public-api
# branch). The
# hax installer does not list these releases. Install each (on Linux, take
# aeneas-linux-x86_64.tar.gz or aeneas-linux-aarch64.tar.gz) with
#
#   release=build-f45e8f5 # or build-c9b289a, build-20db1d0
#   dir=${XDG_CACHE_HOME:-$HOME/.cache}/hax/tools/aeneas/$release
#   mkdir -p "$dir"
#   gh release download "$release" -R vicsn/aeneas -p aeneas-macos-aarch64.tar.gz -O - |
#     tar xz -C "$dir"
set -eu
target=${1:?usage: extract.sh TARGET}
cd "$(dirname "$0")/$target"
out=${CARGO_TARGET_DIR:-"$(cd ../.. && pwd)/target"}/verification/$target
# The first library is the target's; the second, Gen, is the extraction.
lib=$(sed -n '/^\[\[lean_lib\]\]/,$ s/^name = "\(.*\)"/\1/p' lean/lakefile.toml | head -n 1)
tools_dir=${XDG_CACHE_HOME:-"$HOME/.cache"}/hax/tools
if [ -f production.args ]; then
  # A file release names another release of the same fork (sake_public).
  release=build-c9b289a
  [ -f release ] && release=$(cat release)
  charon=${CHARON:-"$tools_dir/aeneas/$release/charon"}
  aeneas=${AENEAS:-"$tools_dir/aeneas/$release/aeneas"}
else
  charon=${CHARON:-"$tools_dir/charon/nightly-2026.10.31/charon"}
  aeneas=${AENEAS:-"$tools_dir/aeneas/build-f45e8f5/aeneas"}
fi

mkdir -p "$out/llbc"
llbc_dir=$(cd "$out/llbc" && pwd)
stage=$(mktemp -d "$llbc_dir/extract.XXXXXX")
trap 'rm -rf "$stage"' EXIT
llbc="$stage/$target.llbc"
aeneas_flag=
if [ -f production.args ]; then
  # The file holds one argument per line.
  set --
  while IFS= read -r arg || [ -n "$arg" ]; do
    set -- "$@" "$arg"
  done <production.args
  target_dir="$out/charon"
  (cd ../.. && RUSTFLAGS="--cfg lawful" CARGO_TARGET_DIR="$target_dir" \
    "$charon" cargo --preset=aeneas --dest-file "$llbc" "$@")
  # Production implements standard library traits whose Lean models have only some of the
  # methods: leave the others out of the extracted implementations.
  aeneas_flag=-filter-trait-methods
else
  CARGO_TARGET_DIR="$out/charon" "$charon" cargo --preset=aeneas --dest-file "$llbc" -- --locked --lib
fi

# A file aeneas.args holds more options of Aeneas, one per line, such as the externals to abstract
# (sake_public).
set --
if [ -f aeneas.args ]; then
  while IFS= read -r arg || [ -n "$arg" ]; do
    set -- "$@" "$arg"
  done <aeneas.args
fi
"$aeneas" -backend lean -split-files -loops-to-rec -extra-includes CommonwareVerification.Prelude \
  ${aeneas_flag:+"$aeneas_flag"} "$@" -dest "$stage" -subdir "$lib/Gen" "$llbc"
gen="$out/$lib/Gen"
rm -rf "$gen"
mkdir -p "$gen"
for name in Types Funs; do
  cp "$stage/$lib/Gen/$name.lean" "$gen/$name.lean"
done
# Production calls standard library items that Aeneas neither extracts nor models. Aeneas declares
# them as axioms in templates; we declare them as `opaque` constants instead, which Lean does not
# count as axioms: proofs hold for every definition of them, so these files trust nothing, and a
# proof that needs what one of them does needs a model of it first.
if [ -f production.args ]; then
  for name in TypesExternal FunsExternal; do
    template="$stage/$lib/Gen/${name}_Template.lean"
    if [ -f "$template" ]; then
      sed -e 's/^-- This is a template file: .*/-- Written by verification\/extract.sh from the template of Aeneas: each axiom is an opaque constant./' \
        -e 's/^axiom /opaque /' -e 's/^axiom$/opaque/' "$template" >"$gen/$name.lean"
    fi
  done
fi
