#!/bin/sh
# Check the claims about `Strategy::fold`: their Rust tests, then the extraction from
# commonware-parallel and the Lean proofs (verification/proofs/CommonwareParallel) with cargo lawful
# (on PATH).
#
# Usage: check.sh
#   FAST=1       skip the Rust tests for a quick loop on the proofs.
# Run it without FAST before each commit.
set -eu
cd "$(dirname "$0")"

if [ -z "${FAST:-}" ]; then
  (cd ../.. && cargo test --locked -p commonware-parallel --lib formal)
fi

(cd ../.. && cargo lawful check -p commonware-parallel)
