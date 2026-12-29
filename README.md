# Wavetime: Local Tick Dynamics, General Relativity, Black Holes, Weave Coupling, and Cosmology Without a Time Dimension

[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25770418.svg)](https://doi.org/10.5281/zenodo.25770418)
[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25770221.svg)](https://doi.org/10.5281/zenodo.25770221)

Companion archive for **Enrique Nelson** (2026), containing the 31-page single-column preprint PDF, canonical manuscript source, reproducible vector figures, self-contained arXiv LaTeX source, standalone Lean 4 (`v4.36.0`) five-suite formalization, and complete four-kernel verification records.

## Repository Contents

- `Draft.pdf` — 31-page single-column preprint PDF (typeset with Rxiv-Maker `rxiv_maker_style.cls`; `0` errors, `0` overfull boxes, `0` undefined references, `0` missing characters, `0` forbidden fonts).
- `Draft.md` — Canonical master manuscript source (243-word abstract, `791/791` cited `Wavetime.*` declarations resolved).
- `FIGURES/` — Reproducible vector PDF and 300-DPI PNG figures (`strong_field`, `birefringence`, `expansion_backreaction`).
- `arxiv-source/` — Self-contained LaTeX package (`Draft.tex`, `rxiv_maker_style.cls`, `03_REFERENCES.bib`, `README.txt`, `RXIV-MAKER-LICENSE.txt`, and `FIGURES/*.pdf`) verified to compile in three `pdflatex -no-shell-escape` passes with zero errors or overfull boxes.
- `lean/` — Standalone Lean 4 (`v4.36.0`) development with pinned Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):
  - `Wavetime.lean` + `Wavetime/` (`Part01`–`Part03`: 3 modules, 702 lines, 41 theorems/lemmas, 25 definitions, 21 `#print axioms`)
  - `WavetimeGR.lean` + `WavetimeGR/` (`Part01`–`Part11`: 11 modules, 3,027 lines, 203 theorems/lemmas, 78 definitions, 171 `#print axioms`)
  - `WavetimeBH.lean` + `WavetimeBH/` (`Part01`–`Part34`: 34 modules, 8,368 lines, 409 theorems/lemmas, 143 definitions, 285 `#print axioms`)
  - `WavetimeBHNovel.lean` + `WavetimeBHNovel/` (`Part01`–`Part14`: 14 modules, 2,920 lines, 172 theorems/lemmas, 37 definitions, 172 `#print axioms`)
  - `WavetimeLightspeed.lean` + `WavetimeLightspeed/` (`Part01`–`Part14`: 14 modules, 2,464 lines, 149 theorems/lemmas, 30 definitions, 129 `#print axioms`)
  - `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`
- `tools/` — Reproducible figure generator (`figures_wavetime.py`), manuscript/source-fidelity guard (`guard_paper.py`), and Rxiv-Maker PDF/arXiv builder (`build_rxiv.py`).
- `checker/` & `Audit-Final-Checker.md` — Four-kernel verification scripts (`MainDual.lean`, `run_checkers.sh`, `verify.sh`, `inventory.py`, `statements.py`) and complete verification records (`nanoda.log`, `conleche.log`, `conron.log`, `negative-controls.log`, `inventory.json`, `statements.json`, `sources.sha256`, `export.sha256`, `sorry.log`, `leanchecker-paranoid.log`).
- `LICENSE`, `CITATION.cff`, `.gitignore` — Dual licensing (CC BY 4.0 for prose/figures, MIT for Lean/scripts) and citation metadata formatted for GitHub–Zenodo archiving.

## Verification & Reproduction

### 1. Build and check the Lean 4 library (requires `leanprover/lean4:v4.36.0`)

```bash
cd lean
lake exe cache get
lake build
cd ..
bash checker/verify.sh
```

The five-suite export (`552,218,630` bytes, `2,124` project constants including `1,660` theorems, `68,056` total transitive closure declarations; `76` suite modules / `81` `.lean` files, `17,481` suite lines, `974` theorems/lemmas, `313` definitions, `778` `#print axioms`) passed four independent kernels with zero `sorry` and axioms strictly confined to `{propext, Classical.choice, Quot.sound}`:

- **Lean 4 C++ kernel (`v4.36.0`):** `Build completed successfully (18,416 jobs)`, exit `0`
- **`nanoda` (`0.4.32`, Rust):** `Checked 68056 declarations with no errors` (`33.67 s`, exit `0`)
- **`con-leche --verified` (Lean FRO):** `accepted 65785 declarations (--verified)` (`69,107` environment constants, `66.71 s`, exit `0`)
- **`con-ron --verified` (verified Rust port of `con-leche`):** `accepted 65785 declarations (--verified)` (`69,107` environment constants, `78.64 s`, exit `0`)

Negative controls (`sorry`, `native_decide`, custom `axiom : False`, and a tampered export changing `4` to `5`) are rejected or declined by all three external kernels, while the untampered control is accepted by all three. See `Audit-Final-Checker.md` for full details (including notes on `lean4lean` and `leanchecker-paranoid`).

### 2. Run the full external multi-kernel re-check

```bash
bash checker/run_checkers.sh
```

### 3. Rebuild figures and PDF

```bash
python3 tools/figures_wavetime.py
python3 tools/build_rxiv.py   # requires rxiv-maker Python package + pdflatex
```

## Companion Papers

- **Hexagonal Mesh (`Nelson, 2026a`):** *Dimensionless Invariants and Convergence on a Close-Packed Hexagonal Mesh* — Preprint: [10.5281/zenodo.25659781](https://doi.org/10.5281/zenodo.25659781) (`v1.0.0`: [10.5281/zenodo.25659782](https://doi.org/10.5281/zenodo.25659782)) · Software archive: [10.5281/zenodo.25659631](https://doi.org/10.5281/zenodo.25659631) (`v1.0.0`: [10.5281/zenodo.25659632](https://doi.org/10.5281/zenodo.25659632)) · GitHub: `https://github.com/Enrique-ZA/hex-mesh`.
- **Elementary Particles (`Nelson, 2026b`):** *Derivation of the Standard Model Mass Spectrum from Strands, α, G and the Heat-Kernel Charge Cost* — Preprint: [10.5281/zenodo.25713191](https://doi.org/10.5281/zenodo.25713191) · Software archive: [10.5281/zenodo.25713013](https://doi.org/10.5281/zenodo.25713013) · GitHub: `https://github.com/Enrique-ZA/ep`.

## License

- **Manuscript & figures (`Draft.pdf`, `Draft.md`, `FIGURES/`, `arxiv-source/`):** Creative Commons Attribution 4.0 International (CC BY 4.0).
- **Lean 4 formalization and verification scripts (`lean/`, `tools/`, `checker/`):** MIT License (see `LICENSE`).

## Citation

Use GitHub's **Cite this repository** button (backed by `CITATION.cff`).
