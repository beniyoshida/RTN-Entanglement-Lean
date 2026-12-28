#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
log=$(mktemp "${TMPDIR:-/tmp}/rtn-verify.XXXXXXXX")
trap 'rm -f "$log"' EXIT
bash verify_ep.sh | tee "$log"
export RTN_EP_RUN
RTN_EP_RUN=$(sed -n 's/^Verification directory //p' "$log")
test -f "$RTN_EP_RUN/EPMain.olean"
cmp EPFinalStatements.txt "$RTN_EP_RUN/statements.txt"
bash verify_ef.sh | tee "$log"
ef=$(sed -n 's/^Verification directory //p' "$log")
cmp EFFinalStatements.txt "$ef/statements.txt"
echo "PASS both audits and both statement comparisons"
