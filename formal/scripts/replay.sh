#!/usr/bin/env bash
# Records the real server, builds and audits the Lean model, replays the recordings, and shows
# that the replay catches injected faults and damaged recordings. Run from anywhere. Cargo
# builds where CARGO_TARGET_DIR says, as for any cargo command.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
failed=0

echo "== record: cargo test --features faults --test formal_replay"
rm -rf replay/traces
recorded=$(mktemp)
if (cd .. && cargo test --features faults --test formal_replay -q > "$recorded" 2>&1); then
  grep -E "^test result" "$recorded"
else
  grep -E "^test result|FAILED|panicked" "$recorded" || tail -20 "$recorded"
  failed=1
fi
rm -f "$recorded"

echo "== build and audit"
lake build 2>&1 | grep -E "error|Build completed" || true
lake env lean Audit.lean > STATEMENTS.txt
grep "AUDIT PASSED" STATEMENTS.txt

bin=.lake/build/bin/file-system-replay
traces=(replay/traces/*.jsonl)

echo "== replay"
if ! "$bin" "${traces[@]}"; then failed=1; fi

echo "== injected faults (each must disagree)"
out=$(mktemp)
faults=(revocation-le no-exclude-check no-restore-stamp no-if-version store-only-recovery
  old-exclude-check ctime-only-version two-record-restore labels-ignored accessed-stamps
  no-replace-check replaces-anyway no-hold numbers-reused copy-any-version read-any-version verify-without-hash
  delete-left-out complete-early lists-on-top root-is-a-file import-ignores-exclude denied-is-absent
  offset-too-far no-fence whole-seconds purge-forgotten no-seq no-identity purges-the-trash no-birth switch-puts-nothing store-is-local)
for fault in "${faults[@]}"; do
  if "$bin" --fault "$fault" "${traces[@]}" > "$out" || ! grep -q DISAGREE "$out"; then
    echo "NOT CAUGHT $fault"; failed=1
  else
    echo "caught $fault: $(grep -c DISAGREE "$out") disagreements, first: $(grep -m1 DISAGREE "$out" | sed 's/^ *//')"
  fi
done

rm -f "$out"

echo "== damaged recordings (each must disagree)"
damaged=$(mktemp -d)
caught=0; total=0
python3 -I scripts/damage.py replay/traces "$damaged" > "$damaged/list" || failed=1
for file in $(grep jsonl "$damaged/list"); do
  total=$((total + 1))
  if "$bin" "$file" > /dev/null; then echo "NOT CAUGHT $(basename "$file")"; failed=1; else caught=$((caught + 1)); fi
done
echo "damaged recordings caught: $caught of $total"
rm -rf "$damaged"

exit $failed
