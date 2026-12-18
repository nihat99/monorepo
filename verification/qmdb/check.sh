#!/bin/sh
# Check the QMDB verification: production's QMDB under fuzzing, then the extraction and the Lean
# proofs (of the floor walk, the index chain and exclusion proofs, with every other claim of
# commonware-storage) with cargo lawful (on PATH), whose proofs are in
# verification/proofs/CommonwareStorage.
#
# Usage: check.sh
#   FUZZ_SECONDS  how long each fuzz target runs (default 60).
#   FAST=1        skip the fuzz targets and the unit tests for a quick loop on the proofs.
# Run it without FAST before each commit.
set -eu
cd "$(dirname "$0")"

if [ -z "${FAST:-}" ]; then
  nightly=$(sed -n 's/^nightly = "\(.*\)"/\1/p' ../../.github/toolchains.toml)
  for target in qmdb_any_unordered_operations qmdb_any_ordered_operations qmdb_formal; do
    (cd ../../storage/fuzz && cargo "+$nightly" fuzz run "$target" --fuzz-dir . -- \
      -max_total_time="${FUZZ_SECONDS:-60}" -rss_limit_mb=4000)
  done
  (cd ../.. && cargo test --locked -p commonware-storage --features fuzzing --lib -- \
    index::formal qmdb::floor::formal qmdb::current::ordered::formal)
fi

(cd ../.. && cargo lawful check -p commonware-storage)
