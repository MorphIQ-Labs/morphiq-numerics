#!/usr/bin/env sh
# Replays a cross-check corpus through an extracted checker in parallel
# processes, for scripts/check_formal.sh. Every line is independent, so the
# lines of each operation are dealt round-robin to local workers and each part is checked by
# its own process. The bivariate lines belong to another checker and are left
# out here, as the checker itself leaves them out.
#
# It fails if any process fails, and unless the processes together report
# exactly one case for every line dealt to them.
#
# FORMAL_REPLAY_JOBS sets the number of processes (default nproc).
#
# usage: formal_replay.sh <checker> <corpus>
set -eu
if [ $# -ne 2 ]; then
  echo "usage: $0 <checker> <corpus>" >&2
  exit 2
fi
checker=$(realpath "$1")
corpus=$(realpath "$2")
jobs=${FORMAL_REPLAY_JOBS:-$(nproc)}
[ "$jobs" -ge 1 ] || { echo "FORMAL_REPLAY_JOBS must be at least 1" >&2; exit 2; }

work=$(mktemp -d "${TMPDIR:-/tmp}/formal-replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
lines=$(awk -v n="$jobs" -v dir="$work" '
  !/^bvn_/ { print > (dir "/part" (seen[$1]++ % n)); count++ }
  END { print count + 0 }' "$corpus")
[ "$lines" -gt 0 ] || { echo "$corpus: no cases to replay" >&2; exit 1; }

pids=
for part in "$work"/part*; do
  (
    started=$(date +%s)
    rc=0
    "$checker" "$part" || rc=$?
    echo "formal timing: replay ${part##*/} $(( $(date +%s) - started )) seconds (exit $rc)" >&2
    exit "$rc"
  ) > "$part.log" 2> "$part.err" &
  pids="$pids $!:$part"
done
status=0
cases=0
mismatches=0
for entry in $pids; do
  part=${entry#*:}
  wait "${entry%%:*}" || status=1
  cat "$part.err" >&2
  counts=$(sed -n 's/^internal crosscheck: \([0-9][0-9]*\) cases, \([0-9][0-9]*\) mismatches$/\1 \2/p' "$part.log")
  if [ -z "$counts" ]; then
    echo "a replay process reported no case count" >&2
    status=1
    continue
  fi
  if [ "$(printf '%s\n' "$counts" | wc -l)" -ne 1 ] || [ "${counts% *}" -ne "$(wc -l < "$part")" ]; then
    echo "replay count does not match ${part##*/}" >&2
    status=1
  fi
  cases=$((cases + ${counts% *}))
  mismatches=$((mismatches + ${counts#* }))
done
echo "internal crosscheck: $cases cases, $mismatches mismatches"
if [ "$cases" -ne "$lines" ]; then
  echo "the replay checked $cases cases, not the corpus's $lines" >&2
  status=1
fi
[ "$mismatches" -eq 0 ] || status=1
exit "$status"
