#!/bin/sh
# Report, for every formal claim, how many of the source lines it runs are trusted (in a formal
# module, formal.rs or formal/) and how many are production, with verification/coverage/trusted.py.
# Arguments go to trusted.py: --write sets the last line of each claim's doc comment to its
# percentage of trusted lines, and --check fails if one is stale. --check also runs public.sh,
# which fails unless every claim calls a public library function of production or is a listed
# exception. Outputs go to $OUT (default target/claim-coverage).
#
# Needs the extraction of every target in cargo lawful's Lean project: `cargo lawful extract` (or
# check) for the whole workspace, or for the packages of the targets with -p.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
out=${OUT:-$root/target/claim-coverage}
mkdir -p "$out"
cd "$root/verification"
claims=""
for target in merkle qmdb sake reed_solomon coding parallel; do
  sh coverage/claims.sh "$target" "$out/$target.tsv"
  claims="$claims $target=$out/$target.tsv"
done
status=0
# shellcheck disable=SC2086
python3 -I coverage/trusted.py --claims $claims "$@" || status=$?
case " $* " in
  *" --check "*) CLAIM_TSVS=$claims sh coverage/public.sh --check || status=$? ;;
  *" --write "*) CLAIM_TSVS=$claims sh coverage/public.sh --write || status=$? ;;
esac
exit "$status"
