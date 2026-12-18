#!/bin/sh
# Report which public entrypoints reach functions that the formal claims cover, in four sections:
# commonware-storage (the Merkle and QMDB claims), commonware-cryptography (the SAKE and
# Reed-Solomon claims), commonware-coding (the coding claims) and commonware-parallel (the fold
# claim).
# An optional argument limits the report to entrypoints under a file prefix, and to the section of
# the crate it names, for example `verification/coverage/run.sh storage/src/qmdb/` or
# `verification/coverage/run.sh cryptography/src/handshake/sake/`. Outputs go to $OUT (default
# target/claim-coverage).
#
# Needs cargo-dylint and the Dylint toolchain (just install-dylint-toolchain), the pinned nightly
# for rustdoc JSON, and the extraction of every target (see trusted.sh).
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
out=${OUT:-$root/target/claim-coverage}
mkdir -p "$out"
nightly=$(sed -n 's/^nightly = "\(.*\)"/\1/p' "$root/.github/toolchains.toml")
only=${1:-}
cd "$root"

# The public entrypoints and the call graph of the package $1, whose crate is $2 and whose sources
# are under $3.
graph() {
  cargo "+$nightly" rustdoc -q -p "$1" --lib -- -Z unstable-options --output-format json
  # The lint runs only when Cargo checks the crate again.
  if [ ! -f "$out/$2.json" ]; then
    touch "$3/src/lib.rs"
  fi
  CLAIM_CALLGRAPH_OUT="$out" cargo dylint -q --path verification/coverage/callgraph -- \
    -p "$1" --lib
}

# The report for crate $1 from the claim files that follow, as a section headed $title.
report() {
  crate=$1
  shift
  echo "## $title"
  echo
  python3 -I verification/coverage/report.py \
    --crate "$crate" \
    --rustdoc "target/doc/$crate.json" \
    --graph "$out/$crate.json" \
    --claims "$@" \
    --only "$only" \
    --json "$out/report-$crate${only:+-$(echo "$only" | tr / -)}.json"
}

case "$only" in
  "" | storage/*)
    graph commonware-storage commonware_storage storage
    # The functions each claim reaches.
    sh verification/coverage/claims.sh merkle "$out/merkle.tsv"
    sh verification/coverage/claims.sh qmdb "$out/qmdb.tsv"
    title="commonware-storage: Merkle and QMDB"
    report commonware_storage "$out/merkle.tsv" "$out/qmdb.tsv"
    ;;
esac

case "$only" in
  "" | cryptography/*)
    [ -z "$only" ] && echo
    graph commonware-cryptography commonware_cryptography cryptography
    sh verification/coverage/claims.sh sake "$out/sake.tsv"
    sh verification/coverage/claims.sh sake_public "$out/sake_public.tsv"
    sh verification/coverage/claims.sh reed_solomon "$out/reed_solomon.tsv"
    title="commonware-cryptography: SAKE and Reed-Solomon"
    report commonware_cryptography "$out/sake.tsv" "$out/sake_public.tsv" "$out/reed_solomon.tsv"
    ;;
esac

case "$only" in
  "" | coding/*)
    [ -z "$only" ] && echo
    graph commonware-coding commonware_coding coding
    sh verification/coverage/claims.sh coding "$out/coding.tsv"
    title="commonware-coding: Reed-Solomon commitments"
    report commonware_coding "$out/coding.tsv"
    ;;
esac

case "$only" in
  "" | parallel/*)
    [ -z "$only" ] && echo
    graph commonware-parallel commonware_parallel parallel
    sh verification/coverage/claims.sh parallel "$out/parallel.tsv"
    title="commonware-parallel: the sequential fold"
    report commonware_parallel "$out/parallel.tsv"
    ;;
esac
