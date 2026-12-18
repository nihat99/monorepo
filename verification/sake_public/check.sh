#!/bin/sh
# Check the claims about SAKE's public steps: the claims' Rust tests, then the extraction from commonware-cryptography and the
# Lean proofs (verification/proofs/CommonwareCryptography) with cargo lawful (on PATH), which
# proves every claim of the crate.
#
# Usage: check.sh
#   FAST=1       skip the Rust tests for a quick loop on the proofs.
# Run it without FAST before each commit.
set -eu
cd "$(dirname "$0")"

if [ -z "${FAST:-}" ]; then
  (cd ../.. && cargo test --locked -p commonware-cryptography --lib handshake::sake)
fi

(cd ../.. && cargo lawful check -p commonware-cryptography)
