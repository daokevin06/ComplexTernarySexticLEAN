#!/usr/bin/env bash
set -euo pipefail
if grep -nErw --include='*.lean' 'sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx' TernarySextic TernarySextic.lean Audit.lean
then
  exit 1
fi
lake build
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean Audit.lean | tee "$log"
python3 - "$log" <<'PY'
import pathlib, re, sys
output = pathlib.Path(sys.argv[1]).read_text()
expected = pathlib.Path('Audit.lean').read_text().count('#print axioms')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
if len(reports) + output.count("does not depend on any axioms") != expected or not expected:
    sys.exit("Missing axiom report")
for report in reports:
    extra = set(map(str.strip, report.split(','))) - allowed
    if extra:
        sys.exit(f"Unexpected axioms {extra}")
PY
