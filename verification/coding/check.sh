#!/bin/sh
# Check the Reed-Solomon coding verification: the claims' Rust tests, then the extraction from
# commonware-coding and the Lean proofs (verification/proofs/CommonwareCoding) with cargo lawful
# (on PATH).
#
# Usage: check.sh
#   FAST=1       skip the Rust tests for a quick loop on the proofs.
# Run it without FAST before each commit.
set -eu
cd "$(dirname "$0")"

if [ -z "${FAST:-}" ]; then
  (cd ../.. && cargo test --locked -p commonware-coding --lib reed_solomon)
fi

(cd ../.. && cargo lawful check -p commonware-coding)
