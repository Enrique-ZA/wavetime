#!/usr/bin/env bash
# Quick verification helper for the Wavetime release package.
# Run from release/: bash checker/verify.sh
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT/lean"
lake build
cd "$ROOT"
python3 tools/guard_paper.py
python3 - <<'PY' > checker/sorry.log
import re
from pathlib import Path
root = Path("lean")
files = sorted(
    [root / f"{d}.lean" for d in ("Wavetime", "WavetimeGR", "WavetimeBH", "WavetimeBHNovel", "WavetimeLightspeed")]
    + [p for d in ("Wavetime", "WavetimeGR", "WavetimeBH", "WavetimeBHNovel", "WavetimeLightspeed") for p in sorted((root / d).glob("*.lean"))]
)
bad_sorry, bad_admit, bad_native, bad_axiom = [], [], [], []
for f in files:
    src = re.sub(r"/-.*?-/", "", f.read_text(encoding="utf-8"), flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    if re.search(r"\bsorry\b", src): bad_sorry.append(str(f))
    if re.search(r"\badmit\b", src): bad_admit.append(str(f))
    if re.search(r"\bnative_decide\b", src): bad_native.append(str(f))
    if re.search(r"^\s*axiom\b", src, re.M): bad_axiom.append(str(f))
print(f"files={len(files)} sorry={len(bad_sorry)} {bad_sorry} admit={len(bad_admit)} {bad_admit} native_decide={len(bad_native)} {bad_native} custom_axiom={len(bad_axiom)} {bad_axiom}")
assert not (bad_sorry or bad_admit or bad_native or bad_axiom)
PY
cat checker/sorry.log
printf 'VERIFICATION PASSED\n'
