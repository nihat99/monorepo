#!/bin/sh
# Check the claims about `Strategy::fold`: their Rust tests, a reproducible extraction from
# commonware-parallel, and the Lean proofs.
#
# Usage: check.sh [LAKE_TARGET...]
#   FAST=1       skip the Rust tests for a quick loop on the proofs.
#   LAKE_TARGET  build only these Lean targets, for example CommonwareParallel.Fold.
# Run it without FAST and without targets before each commit.
set -eu
cd "$(dirname "$0")"

if [ -z "${FAST:-}" ]; then
  (cd ../.. && cargo test --locked -p commonware-parallel --lib formal)
fi

../prove.sh parallel "$@"
