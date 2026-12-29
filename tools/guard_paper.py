#!/usr/bin/env python3
"""Strict mechanical & Lean-source-fidelity guard for Wavetime Draft.md.

Portable: works from both the authoring layout (Paper/tools/guard_paper.py)
and the release archive layout (release/tools/guard_paper.py).
"""
from __future__ import annotations
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE_DIR = HERE.parent
if (BASE_DIR / "lean" / "Wavetime").is_dir():
    DRAFT = BASE_DIR / "Draft.md"
    LEAN_ROOT = BASE_DIR / "lean"
else:
    DRAFT = BASE_DIR / "Draft.md"
    LEAN_ROOT = BASE_DIR.parent

ALLOWED_DIRS = ["Wavetime", "WavetimeGR", "WavetimeBH", "WavetimeBHNovel", "WavetimeLightspeed"]
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(?:theorem|lemma|def|structure|abbrev|inductive|class)\s+([A-Za-z_][A-Za-z0-9_'.]*)",
    re.M,
)

REQUIRED_NOGOS = [
    "u3Coeff_zero",
    "strong_field_distinguishes",
    "kappa_not_unique",
    "total_power_ne_tensor",
    "amps_firewall_rank_continuum",
    "hh_occupation_ne_one_all",
    "matsubara_action_shell_independent",
    "entropy_four_pi_ne_one",
    "sphereModeArea_circumferential_ne_cellArea",
    "no_constant_quantum_cell",
    "coreLogEnergy_tendsto",
    "kerr_horizon_speed_le",
    "no_tick_observable_is_shear_response",
    "kelvin_no_linear_tower",
    "tt_symGradient_eq_zero",
    "kappa_admissible",
    "couplingLaw_truncation_not_forced",
    "staticWeave_lightSpeed_tendsto_zero",
    "weaveExpansion_hubble_degeneracy",
    "inv_alpha_not_birefringence",
]

REQUIRED_CLOSURES = [
    "tendsto_discreteWave_3D",
    "tendsto_discreteWave_3D_localTick",
    "waveStep_light_cone",
    "cfl_3D_iff",
    "tick_massCostIsotropic_eq_geodesic",
    "discreteKG_continuum_limit",
    "soliton_boost_gappedDispersion",
    "sphereModeArea_horizon_eq_cellArea",
    "efBox_vaidya_div_r",
    "selfSimilarVaidya_exact_solution",
    "amps_resolved_by_isometric_encoding",
    "amps_tradeoff_coexists_with_no_firewall",
    "couplingLaw_forced",
    "couplingLaw_forced_poly",
    "coupling_inputs_derived",
    "maximalCoupling_deadbeat_iff",
    "uncoupled_no_early_signal",
    "twoPoleStep_sync_iff",
    "massCostDiffusion_lightSpeed_floor",
    "massCostDiffusion_l2_le",
    "monopoleCell_eos_neg_one",
    "imperfectContainment_eos",
    "weaveScaleFactor_friedmann_eq",
    "planck2018_transition_redshift_bounds",
    "birefringence_half_alpha_iff",
    "birefringence_relative_shift_eq",
    "beta_half_alpha_deg_bounds",
    "birefPull_ACT",
    "macroAccel_eq_avg_add_two_var",
    "twoRegion_hubble_bracket",
    "twoRegion_backreaction_le",
    "void_filament_tick_clock_ratio",
    "macroAccel_with_monopoleCell",
]


def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def collect_symbols(files: list[Path]) -> dict[str, set[str]]:
    syms: dict[str, set[str]] = {}
    for f in files:
        nc = strip_comments(f.read_text(errors="replace"))
        ns_stack: list[str] = []
        current_inductive: str | None = None
        for line in nc.splitlines():
            m_ns = re.match(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)", line)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                current_inductive = None
                continue
            m_end = re.match(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_.]*)", line)
            if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
                ns_stack.pop()
                current_inductive = None
                continue
            m_d = DECL_RE.match(line)
            if m_d:
                raw = m_d.group(1)
                prefix = ".".join(ns_stack)
                full = f"{prefix}.{raw}" if prefix else raw
                for key in {raw, full}:
                    syms.setdefault(key, set()).add(str(f.relative_to(LEAN_ROOT)))
                if prefix.startswith("Wavetime."):
                    syms.setdefault(f"Wavetime.{raw}", set()).add(str(f.relative_to(LEAN_ROOT)))
                current_inductive = full if re.search(r"\binductive\s+", line) else None
                continue
            if current_inductive:
                m_ctor = re.match(r"^\s*\|\s+([A-Za-z_][A-Za-z0-9_'.]*)", line)
                if m_ctor:
                    syms.setdefault(f"{current_inductive}.{m_ctor.group(1)}", set()).add(str(f.relative_to(LEAN_ROOT)))
                elif line.strip() and not line.startswith(" "):
                    current_inductive = None
    return syms


def main() -> int:
    errors: list[str] = []
    if not DRAFT.is_file():
        print(f"FAIL: missing {DRAFT}")
        return 1
    text = DRAFT.read_text(encoding="utf-8")

    allowed_files_by_suite: dict[str, list[Path]] = {}
    all_allowed_files: list[Path] = []
    for d in ALLOWED_DIRS:
        fls = sorted((LEAN_ROOT / d).glob("*.lean"))
        allowed_files_by_suite[d] = fls
        all_allowed_files.extend(fls)

    allowed_syms = collect_symbols(all_allowed_files)
    suite_syms = {d: collect_symbols(fls) for d, fls in allowed_files_by_suite.items()}

    forbidden_files = [
        p for p in LEAN_ROOT.rglob("*.lean")
        if ".lake" not in p.parts
        and p.parent.name not in ALLOWED_DIRS
        and p.name not in {f"{d}.lean" for d in ALLOWED_DIRS}
    ]
    forbidden_syms = collect_symbols(forbidden_files)
    forbidden_only_syms = set(forbidden_syms.keys()) - set(allowed_syms.keys())

    for fp in forbidden_files:
        stem = fp.stem
        if len(stem) >= 8 and re.search(rf"\b{re.escape(stem)}\b", text):
            errors.append(f"Forbidden Lean file referenced: {fp.name}")

    cited_full = sorted(set(re.findall(r"\bWavetime\.[A-Za-z_][A-Za-z0-9_.]*", text)))
    unknown_cited = [c for c in cited_full if c not in allowed_syms]
    if unknown_cited:
        errors.append(f"Unknown / unverified Wavetime.* citations ({len(unknown_cited)}): {unknown_cited[:10]}")

    code_spans = set(re.findall(r"`([A-Za-z_][A-Za-z0-9_.]*)`", text))
    leaked_forbidden = sorted(s for s in code_spans if s in forbidden_only_syms and len(s) >= 8)
    if leaked_forbidden:
        errors.append(f"Forbidden-only Lean symbols cited: {leaked_forbidden[:10]}")

    suite_hits = {d: set() for d in ALLOWED_DIRS}
    for c in cited_full:
        for d in ALLOWED_DIRS:
            if c in suite_syms[d]:
                suite_hits[d].add(c)
    mins = {"Wavetime": 12, "WavetimeGR": 28, "WavetimeBH": 55, "WavetimeBHNovel": 40, "WavetimeLightspeed": 25}
    for d, mn in mins.items():
        if len(suite_hits[d]) < mn:
            errors.append(f"Suite {d} citation count {len(suite_hits[d])} < required {mn}")
    if len(cited_full) < 160:
        errors.append(f"Total unique verified Wavetime.* citations {len(cited_full)} < 160")

    for ng in REQUIRED_NOGOS:
        if f"Wavetime.{ng}" not in cited_full:
            errors.append(f"Missing required honest negative/no-go theorem citation: Wavetime.{ng}")
    for cl in REQUIRED_CLOSURES:
        if f"Wavetime.{cl}" not in cited_full:
            errors.append(f"Missing required closure theorem citation: Wavetime.{cl}")

    if not text.startswith("---\n"):
        errors.append("Missing YAML front matter at top of Draft.md")
    else:
        parts = text.split("---", 2)
        if len(parts) < 3:
            errors.append("Malformed YAML front matter")
        else:
            fm = parts[1]
            for k in ["title:", "author:", "email:", "date:"]:
                if k not in fm:
                    errors.append(f"YAML front matter missing {k}")

    for sec in ["## Abstract", "## 1.", "## Typesetting acknowledgement", "## Use of generative AI", "## Appendix A", "## References"]:
        if sec not in text:
            errors.append(f"Missing required section: {sec}")

    if "## Abstract" in text and "## 1." in text:
        ab_chunk = text[text.index("## Abstract"):text.index("## 1.")]
        if "\n---\n" not in ab_chunk:
            errors.append("Missing `---` separator between Abstract and Section 1")
        ab_body = ab_chunk.split("\n", 1)[1].split("**Keywords:**")[0].strip()
        ab_words = len(ab_body.split())
        if ab_words > 270:
            errors.append(f"Abstract too long ({ab_words} words > 270)")

    if "## References" in text:
        ref_sec = text[text.index("## References"):]
        ref_bullets = re.findall(r"^- ", ref_sec, re.M)
        if len(ref_bullets) < 10:
            errors.append(f"Expected >= 10 `- ` items in ## References, found {len(ref_bullets)}")

    tbl_nums = [int(x) for x in re.findall(r"^\*Table\s+(\d+):", text, re.M)]
    if len(tbl_nums) < 4:
        errors.append(f"Expected >= 4 numbered markdown tables (`*Table N: ...*`), found {len(tbl_nums)}")
    elif tbl_nums != list(range(1, len(tbl_nums) + 1)):
        errors.append(f"Table numbers not sequential 1..N: {tbl_nums}")

    if re.search(r"^ {4,}\$\$", text, re.M):
        errors.append("Found 4-space indented `$$` display math block")

    dd_count = len(re.findall(r"(?<!\\)\$\$", text))
    if dd_count % 2 != 0:
        errors.append(f"Unbalanced `$$` delimiters: count={dd_count}")

    if re.search(r"/home/[A-Za-z0-9_-]+/|/Users/[A-Za-z0-9_-]+/|github\.com/Enrique|ParadoxWant", text, re.I):
        errors.append("Found forbidden local path or hardcoded GitHub URL")
    if re.search(r"\b(?:TODO|TBD|FIXME|XXX)\b", text):
        errors.append("Found unfinished placeholder (TODO/TBD/FIXME/XXX)")
    if re.search(r"strand\s*=\s*string|string\s+charge", text, re.I):
        errors.append("Found forbidden 'strand = string' or 'string charge' comparison")

    if "0.510426609" not in text and "0.51043" not in text:
        errors.append("Missing EP mass quantum m_0 external input note")
    if "delta_{\\mathrm{slip}}" not in text and "\\delta_{\\mathrm{slip}}" not in text and "\\delta_{\\rm slip}" not in text:
        errors.append("Missing EP mass formula m(N) = m_0 |N + \\delta_slip(N)| supersession")
    if "Bastounis" not in text:
        errors.append("Missing Bastounis et al. (2026) Lean-to-prose translation fidelity disclaimer")
    if "10.1242/jcs.265183" not in text:
        errors.append("Missing Rxiv-Maker DOI (10.1242/jcs.265183) in Typesetting acknowledgement")
    if "76" not in text or "974" not in text or "17,481" not in text:
        errors.append("Missing verified Lean totals (76 suite modules / 17,481 lines / 974 theorems)")

    if "---" in text and "## References" in text:
        prose = text.split("---", 2)[2]
        prose = prose[:prose.index("## References")]
        prose = re.sub(r"`[^`]*`", "", prose)
        prose = re.sub(r"\$\$[\s\S]*?\$\$", "", prose)
        prose = re.sub(r"\$[^$\n]*\$", "", prose)
        fp_hits = re.findall(r"\b(?:I|we|We|our|Our|ours|us|my|My|myself)\b", prose)
        if fp_hits:
            errors.append(f"Found first-person pronouns in single-author prose ({len(fp_hits)}): {fp_hits[:10]}")

    print(
        f"GUARD SUMMARY: cited={len(cited_full)} "
        f"(Wavetime={len(suite_hits['Wavetime'])}, GR={len(suite_hits['WavetimeGR'])}, "
        f"BH={len(suite_hits['WavetimeBH'])}, Novel={len(suite_hits['WavetimeBHNovel'])}, "
        f"Lightspeed={len(suite_hits['WavetimeLightspeed'])}), "
        f"tables={len(tbl_nums)}, errors={len(errors)}"
    )
    if errors:
        for e in errors:
            print("  ERROR:", e)
        return 1
    print("GUARD PASSED: 0 errors")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
