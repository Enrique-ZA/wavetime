# Final Checker Audit: Four Kernels on the Wavetime Lean 4 Library

**Manuscript:** `Draft.md` and its single-column Rxiv-Maker edition `Draft.pdf`.

**Date:** 28 December 2026.

**Scope.** This audit verifies the complete five-suite Wavetime Lean 4 formalization (`Wavetime`, `WavetimeGR`, `WavetimeBH`, `WavetimeBHNovel`, and `WavetimeLightspeed`; 76 suite modules + 5 root import modules = 81 `.lean` files, 17,481 suite lines, 974 theorems/lemmas, 313 definitions/structures/abbreviations/inductives, 778 explicit `#print axioms` commands) on Lean `v4.36.0` with pinned Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), using Lean's official C++ kernel and three independent external kernels that share no code with Lean's.

**Records.** All logs, scripts, inventories, statement fingerprints, negative controls, and SHA-256 provenance files live in `checker/`.

## 1. The Four Passing Kernels

| Kernel | Implementation | Version / Mode | Result | Wall Time | Max RSS |
|---|---|---|---|---:|---:|
| **Lean 4** | Official C++ kernel | `leanprover/lean4:v4.36.0` (`-j1 -DElab.async=false`) | `Build completed successfully (18,416 jobs)`, exit `0` | — | — |
| **nanoda** (Chris Bailey) | Independent Rust kernel | `nanoda_lib` `0da9f98` (`0.4.32`), strict axiom allow-list | `Checked 68056 declarations with no errors`, exit `0` | 33.67 s | 716 MiB |
| **con-leche** (Lean FRO) | Lean kernel written in Lean | `v4.36.0`, `--verified --jobs=6` (`ConLeche.no_proof_of_False`) | `accepted 65785 declarations (--verified)`, exit `0` | 66.71 s | 845 MiB |
| **con-ron** (Lean FRO) | Verified Rust port of `con-leche` | `v4.36.0`, `--verified --jobs=6` (`conron.no_proof_of_False`) | `accepted 65785 declarations (--verified)`, exit `0` | 78.64 s | 1.54 GiB |

Both `con-leche --verified` and `con-ron --verified` constructed `69,107` environment constants from `65,815` fold records (8 built-in prelude records, 8 stream copies dropped) and checked `64,718/64,718` deferred tasks across 6 worker threads. `nanoda` counts every exported constant individually (`68,056`); `con-leche` and `con-ron` count declaration records (where an inductive type, its constructors, and its recursor form one record).

### Tools not counted as passing

For full transparency, two additional local binaries in the toolchain directory were tested and are **not** counted among the four passing kernels:

- `lean4lean` (bundled in `v4.36.0/bin/`) reported `incompatible header` on `v4.36.0` `.olean` files and exited `1` (`8.83 s`).
- `leanchecker-paranoid` hit the host's ~13 GiB per-process memory ceiling (exit `143` at `12.8–13.3 GiB` RSS per suite) and did not run to completion (`checker/leanchecker-paranoid.log`).

## 2. Export & Inventory (`checker/inventory.json`)

The export driver `checker/MainDual.lean` (built on `lean4export` `v4.36.0-rc1` source compiled against the `v4.36.0` toolchain) selects every constant whose defining module belongs to `Wavetime`, `WavetimeGR`, `WavetimeBH`, `WavetimeBHNovel`, or `WavetimeLightspeed` (compiler-generated auxiliaries included) together with its full transitive dependency closure across Lean core, Batteries, and Mathlib.

| Field | Value |
|---|---|
| Export file | `wavetime.ndjson` (`552,218,630` bytes) |
| Export SHA-256 | `c0f214c302cd7a4385feb23fc366854e4053de580f35f3e877e5129163e39c63` |
| Export wall time / max RSS | `46.38 s` / `6.68 GiB` |
| Total closure declarations | **`68,056`** |
| Breakdown by kind | `52,164` thm, `12,537` def, `1,079` inductive, `1,186` ctor, `1,081` rec, `4` quot, `3` axiom, `2` opaque |
| Project (`Wavetime.*`) declarations | **`2,124`** (`1,660` thm) |
| Fingerprinted project declarations | **`1,442`** (`checker/statements.json`) |
| Axioms present anywhere in closure | **`["Classical.choice", "Quot.sound", "propext"]`** |
| `sorryAx` / `native_decide` / `unsafe` / `partial` | **`false` / `false` / `[]` / `[]`** |
| Lexical comment-stripped audit (`checker/sorry.log`) | `files=81 sorry=0 admit=0 native_decide=0 custom_axiom=0` |
| `Draft.md` `Wavetime.*` citations resolved | **791 / 791** (`cited_unresolved: []`) |

## 3. Negative Controls (`checker/negative-controls.log`)

Five one-line control modules were compiled on `v4.36.0`, exported identically, and run through all three external kernels:

| Control | `nanoda` | `con-leche --verified` | `con-ron --verified` |
|---|---|---|---|
| `theorem negctl_sorry : 1 = 2 := sorry` | exit `1`: unpermitted axiom `sorryAx` | exit `2`: declined (`1 via sorryAx`) | exit `2`: declined (`1 via sorryAx`) |
| `theorem negctl_native : 2 ^ 20 = 1048576 := by native_decide` | exit `1`: unpermitted axiom | exit `2`: declined (non-standard axiom) | exit `2`: declined (non-standard axiom) |
| `axiom negctl_ax : False; theorem negctl_false : 1 = 2 := negctl_ax.elim` | exit `1`: unpermitted axiom `negctl_ax` | exit `2`: declined (non-standard axiom) | exit `2`: declined (non-standard axiom) |
| `theorem negctl_four : 2 + 2 = 4 := rfl` (positive control) | exit `0`: `Checked 38 declarations` | exit `0`: `accepted 23 declarations` | exit `0`: `accepted 23 declarations` |
| Tampered export (`4` → `5`, proof still `rfl`) | exit `101`: `def_eq` panic | exit `1`: `type mismatch in theorem negctl_four` | exit `1`: `type mismatch in declaration` |

Every bad proof or non-standard axiom was rejected or declined by all three external kernels, and the valid control passed all three.

## 4. Lean `v4.36.0` Port Notes

When migrating the five suites from `v4.35.0-rc3` to `v4.36.0` (with zero changes to any theorem statement), minor tactic-level updates were applied identically to both source and `release/lean/` for Mathlib `v4.36.0` `Real.ofCauchy`/`fun_prop`/`whnf` behavior (`WavetimeGR/Part04, Part08`; `WavetimeBH/Part07, Part09, Part22, Part23, Part30, Part32`; `WavetimeBHNovel/Part01, Part03, Part04, Part07, Part09`). Full source hashes for all 81 `.lean` files plus `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` are recorded in `checker/sources.sha256`.

## 5. Reproduction

```bash
# Quick local Lean build + manuscript guard + comment-stripped sorry audit
bash checker/verify.sh

# Full external multi-kernel re-check (exports ~552 MB NDJSON to ~/tools-ext by default)
bash checker/run_checkers.sh
```
