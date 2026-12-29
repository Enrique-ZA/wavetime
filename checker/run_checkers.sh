#!/usr/bin/env bash
# External four-kernel verification of the Wavetime Lean 4 library (v4.36.0).
#
#   checker/run_checkers.sh [WORKDIR]   (run from release/; EXPORT_OUT=/path keeps the ~552 MB export elsewhere)
#
# Runs Lean 4's official C++ kernel (`lake build`), then exports every constant defined in
# Wavetime, WavetimeGR, WavetimeBH, WavetimeBHNovel, and WavetimeLightspeed (with full dependency
# closure across Lean core, Batteries, and Mathlib) via lean4export_dual (MainDual.lean) and checks
# the export with three independent external kernels:
#   - nanoda (Rust, 0.4.32, permitted_axioms = [propext, Classical.choice, Quot.sound])
#   - con-leche --verified (Lean kernel written in Lean; ConLeche.no_proof_of_False)
#   - con-ron --verified (verified Rust port of con-leche; conron.no_proof_of_False)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
WORK="${1:-$HOME/tools-ext}"
mkdir -p "$WORK"

NANODA_REV=0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929
LH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
CONLECHE="$LH/bin/con-leche"
CONRON="$LH/bin/con-ron"

[ -d "$WORK/nanoda_lib" ] || git clone -q https://github.com/ammkrn/nanoda_lib "$WORK/nanoda_lib"
git -C "$WORK/nanoda_lib" checkout -q "$NANODA_REV"
(cd "$WORK/nanoda_lib" && cargo build --release -q)

X="$WORK/lean4export-4360"
[ -d "$X" ] || git clone -q --branch v4.36.0-rc1 https://github.com/leanprover/lean4export "$X"
echo "leanprover/lean4:v4.36.0" > "$X/lean-toolchain"
cp "$HERE/MainDual.lean" "$X/MainDual.lean"
grep -q lean4export_dual "$X/lakefile.toml" || \
  printf '\n[[lean_exe]]\nname = "lean4export_dual"\nroot = "MainDual"\nsupportInterpreter = true\n' >> "$X/lakefile.toml"
(cd "$X" && lake build lean4export_dual >/dev/null)

NANODA="$WORK/nanoda_lib/target/release/nanoda_bin"
EXP="$X/.lake/build/bin/lean4export_dual"
OUT="${EXPORT_OUT:-$WORK/wavetime.ndjson}"

cd "$ROOT/lean"
lake build > "$HERE/lake-build.log" 2>&1
/usr/bin/time -f "export wall %e s, max RSS %M KiB" \
  lake env "$EXP" Wavetime WavetimeGR WavetimeBH WavetimeBHNovel WavetimeLightspeed \
  --prefix=Wavetime,WavetimeGR,WavetimeBH,WavetimeBHNovel,WavetimeLightspeed > "$OUT" 2> "$HERE/export.err"
sha256sum Wavetime.lean WavetimeGR.lean WavetimeBH.lean WavetimeBHNovel.lean WavetimeLightspeed.lean \
  Wavetime/*.lean WavetimeGR/*.lean WavetimeBH/*.lean WavetimeBHNovel/*.lean WavetimeLightspeed/*.lean \
  lakefile.toml lake-manifest.json lean-toolchain | sort -k2 > "$HERE/sources.sha256"

cd "$ROOT"
sha256sum "$OUT" | sed "s#$OUT#wavetime.ndjson#" > "$HERE/export.sha256"
stat -c '%s bytes' "$OUT" >> "$HERE/export.sha256"

cat > "$WORK/wavetime-nanoda.json" <<JSON
{"export_file_path": "$OUT", "use_stdin": false, "num_threads": 6, "stack_size_bytes": 268435456,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "print_axioms": true, "pp_to_stdout": true, "print_success_message": true}
JSON

{ echo "nanoda_lib $NANODA_REV (0.4.32); lean4export on $("$LH/bin/lean" --version)"
  echo "config: permitted_axioms = [propext, Classical.choice, Quot.sound], unpermitted_axiom_hard_error = true"
  set +e; /usr/bin/time -f "wall %e s, max RSS %M KiB" "$NANODA" "$WORK/wavetime-nanoda.json" 2>&1; rc=$?; set -e; echo "exit=$rc"; } > "$HERE/nanoda.log"

{ echo "con-leche from leanprover/lean4:v4.36.0 (--verified)"
  set +e; CON_LECHE_VERBOSE=1 /usr/bin/time -f "wall %e s, max RSS %M KiB" "$CONLECHE" --verified --jobs=6 --progress=10000 "$OUT" 2>&1; rc=$?; set -e; echo "exit=$rc"; } > "$HERE/conleche.log"

{ echo "con-ron from leanprover/lean4:v4.36.0 (--verified)"
  set +e; CON_LECHE_VERBOSE=1 /usr/bin/time -f "wall %e s, max RSS %M KiB" "$CONRON" --verified --jobs=6 --progress=10000 "$OUT" 2>&1; rc=$?; set -e; echo "exit=$rc"; } > "$HERE/conron.log"

python3 "$HERE/inventory.py" "$OUT" "$HERE/inventory.json" "$ROOT/Draft.md" >/dev/null
python3 "$HERE/statements.py" "$OUT" "$HERE/statements.json" >/dev/null

N="$WORK/negctl-4360"; rm -rf "$N"; mkdir -p "$N/NegCtl"
echo 'theorem negctl_sorry : 1 = 2 := sorry' > "$N/NegCtl/Sorry.lean"
echo 'theorem negctl_native : 2 ^ 20 = 1048576 := by native_decide' > "$N/NegCtl/Native.lean"
printf 'axiom negctl_ax : False\ntheorem negctl_false : 1 = 2 := negctl_ax.elim\n' > "$N/NegCtl/Axiom.lean"
echo 'theorem negctl_four : 2 + 2 = 4 := rfl' > "$N/NegCtl/Tamper.lean"
{ for m in Sorry Native Axiom Tamper; do
    (cd "$N" && "$LH/bin/lean" -R . -o "NegCtl/$m.olean" "NegCtl/$m.lean" >/dev/null 2>&1)
    LEAN_PATH="$N:$LH/lib/lean" "$EXP" "NegCtl.$m" --prefix=NegCtl > "$N/$m.ndjson" 2>/dev/null
  done
  lit=$(grep -o '{"ie":[0-9]*,"natVal":"4"}' "$N/Tamper.ndjson" | head -1)
  sed "s/$lit/${lit/\"4\"/\"5\"}/" "$N/Tamper.ndjson" > "$N/Tampered.ndjson"
  for m in Sorry Native Axiom Tamper Tampered; do
    sed "s#$OUT#$N/$m.ndjson#; s/\"num_threads\": 6/\"num_threads\": 1/" "$WORK/wavetime-nanoda.json" > "$N/$m.json"
    set +e
    nm=$("$NANODA" "$N/$m.json" 2>&1 | grep -v '^$\|run with\|^axiom' | head -1 | cut -c1-140)
    "$NANODA" "$N/$m.json" >/dev/null 2>&1; nc=$?
    cl=$("$CONLECHE" --verified --jobs=1 "$N/$m.ndjson" 2>&1 | grep -v '^con-leche: \(parse\|install\|check\|done\|1 inductive\)' | tail -1 | cut -c1-160)
    "$CONLECHE" --verified --jobs=1 "$N/$m.ndjson" >/dev/null 2>&1; cc=$?
    cr=$("$CONRON" --verified --jobs=1 "$N/$m.ndjson" 2>&1 | grep -v '^con-ron: \(parse\|install\|check\|done\|1 inductive\)' | tail -1 | cut -c1-160)
    "$CONRON" --verified --jobs=1 "$N/$m.ndjson" >/dev/null 2>&1; rc_cr=$?
    set -e
    echo "$m: nanoda exit=$nc :: $nm"
    echo "$m: con-leche exit=$cc :: $cl"
    echo "$m: con-ron exit=$rc_cr :: $cr"
  done; } > "$HERE/negative-controls.log"

tail -n 3 "$HERE/nanoda.log"
tail -n 4 "$HERE/conleche.log"
tail -n 4 "$HERE/conron.log"
cat "$HERE/negative-controls.log"
