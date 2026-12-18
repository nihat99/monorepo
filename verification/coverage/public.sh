#!/bin/sh
# Check that every formal claim calls a public library function of production, with
# verification/coverage/public.py, and print the public functions each claim calls. The claims
# that call none are listed, with the reason their doc comments give, in
# verification/coverage/public-exceptions.txt. Outputs go to $OUT (default target/claim-coverage).
#
# Needs the pinned nightly for rustdoc JSON and the Lean builds of every target
# (verification/T/check.sh or verification/prove.sh T). trusted.sh --check runs it on the claim
# files it writes, which it passes as TARGET=TSV pairs in $CLAIM_TSVS.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
out=${OUT:-$root/target/claim-coverage}
mkdir -p "$out"
nightly=$(sed -n 's/^nightly = "\(.*\)"/\1/p' "$root/.github/toolchains.toml")
cd "$root"
claims=${CLAIM_TSVS:-}
if [ -z "$claims" ]; then
  for target in merkle qmdb sake sake_public reed_solomon coding parallel; do
    (cd "verification/$target/lean" && lake build -q CommonwareVerification.Coverage &&
      lake env lean "../../coverage/$target.lean" > "$out/$target.tsv")
    claims="$claims $target=$out/$target.tsv"
  done
fi
# What the users of each crate whose functions the claims call can call, with default features.
docs=""
for package in commonware-storage commonware-cryptography commonware-coding commonware-codec \
  commonware-parallel; do
  cargo "+$nightly" rustdoc -q -p "$package" --lib -- -Z unstable-options --output-format json
  docs="$docs target/doc/$(echo "$package" | tr - _).json"
done
# shellcheck disable=SC2086
python3 -I verification/coverage/public.py --claims $claims --rustdoc $docs \
  --exceptions verification/coverage/public-exceptions.txt --tsv "$out/public.tsv"
