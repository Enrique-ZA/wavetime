#!/usr/bin/env python3
"""Compile Wavetime Draft.md into a single-column Rxiv-Maker PDF and
self-contained arXiv LaTeX source package.

Portable release script: requires the `rxiv-maker` Python package
(`rxiv_maker.converters.md2tex`), `pypdf`, and `pdflatex`.
Uses `arxiv-source/rxiv_maker_style.cls`, `03_REFERENCES.bib`, and
`RXIV-MAKER-LICENSE.txt` shipped alongside this repository.
"""
from __future__ import annotations
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent.parent
WORK = ROOT / "rxiv-build"
OUT = WORK / "output"
ARXIV_SRC = ROOT / "arxiv-source"

from rxiv_maker.converters.md2tex import convert_markdown_to_latex  # noqa: E402

raw_md = (ROOT / "Draft.md").read_text(encoding="utf-8")
fm_match = re.match(r"^---\n([\s\S]*?)\n---\n", raw_md)
assert fm_match, "Missing YAML front matter in Draft.md"
fm_text = fm_match.group(1)
title = re.search(r'^title:\s*"(.*)"$', fm_text, re.M).group(1)
author = re.search(r'^author:\s*"(.*)"$', fm_text, re.M).group(1)
email = re.search(r'^email:\s*"(.*)"$', fm_text, re.M).group(1)
date_str = re.search(r'^date:\s*"(.*)"$', fm_text, re.M).group(1)

s = raw_md[fm_match.end():].lstrip()
s = re.sub(r"\n---\n", "\n\n", s)
s = re.sub(r"(?m)^> ?", "", s)

fig_inserts = [
    (
        "In cosmology, `Part02.lean` establishes",
        "strong_field",
        "Strong-field clock calibrations in Wavetime. (a) Linear Branch L ($\\tau(x) = (1+x)^{-1}$, dashed) versus GR-matching isotropic Branch G ($\\sqrt{1-2x} = \\tau(m_{\\mathrm{iso}}(u))$, solid), showing the $>1\\%$ split at $x = 0.1$ and Branch L's finite horizon limit $\\tau(1/2) = 2/3$. (b) Exact rational tick excess $\\tau(x) - \\tau(m_{\\mathrm{iso}}(u)) = 2u^2(3+u)/((1+u)(u^2+4u+1))$ over $u = M/(2\\rho) \\in [0, 1)$.",
    ),
    (
        "*Epistemic note:* Identifying the cosmological parity-violating phase excursion",
        "birefringence",
        "Cosmic birefringence from a single primitive weave winding ($\\beta(\\alpha_0) = \\alpha_0/2 \\approx 0.20906^\\circ$, solid red) compared with reported CMB measurements (ACT DR6, joint ACT+Planck, eight Planck NPIPE maps, and WMAP+Planck), zero quanta ($\\beta = 0^\\circ$), and two quanta ($\\beta = \\alpha_0 \\approx 0.4181^\\circ$). Annotated pulls match the certified Lean bounds in `WavetimeGR/Part10.lean`.",
    ),
    (
        "*Epistemic note:* `Wavetime.macroAccel_eq_avg_add_two_var`",
        "expansion_backreaction",
        "Weave expansion and inhomogeneous patch backreaction. (a) Closed-form monopole-cell scale factor $a(t)$ at Planck 2018 $\\Omega_m = 0.315, \\Omega_{\\mathrm{cell}} = 0.685$ versus decelerating matter, marking the certified transition $z_{\\mathrm{tr}} \\in (0.63, 0.64)$ and $w_{\\mathrm{eff}} = -1 + \\delta/3$. (b) Normalized two-region void--filament variance backreaction $2\\operatorname{Var}_{\\mathrm{2R}}/(H_v - H_f)^2 = 2f_v(1-f_v)$ attaining its sharp ceiling $1/2$ at $f_v = 1/2$.",
    ),
]
for anchor, fname, cap in fig_inserts:
    assert anchor in s, f"Anchor not found for figure {fname}: {anchor}"
    block = f"\n![](FIGURES/{fname}.pdf)\n{{#fig:{fname}}} {cap}\n\n"
    s = s.replace(anchor, block + anchor, 1)

math_blocks: dict[str, str] = {}
def protect_math(m: re.Match) -> str:
    key = f"MATHBLOCKTOKEN{len(math_blocks):05d}END"
    expr = m.group(0)
    if expr.startswith("$$"):
        inner = expr[2:-2].strip()
        math_blocks[key] = "\\[\\maxsizebox{\\textwidth}{!}{$\\displaystyle " + inner + "$}\\]"
    else:
        math_blocks[key] = expr.replace(",", r",\allowbreak ")
    return key

code_tokens: dict[str, str] = {}
def protect_code(m: re.Match) -> str:
    key = f"CODESPANTOKEN{len(code_tokens):05d}END"
    code_tokens[key] = m.group(0)
    return key

protected = re.sub(r"`[^`\n]+`", protect_code, s)
protected = re.sub(r"\$\$[\s\S]*?\$\$|(?<!\\)\$[^\n$]+\$", protect_math, protected)
for k, v in code_tokens.items():
    protected = protected.replace(k, v)

protected = protected.replace("&", "AMPERSANDTOKEN")
tagged_lines: list[str] = []
prev_is_num_item = False
for ln in protected.splitlines():
    m_num = re.match(r"^(\d+)\.\s+", ln)
    if m_num:
        if not prev_is_num_item:
            tagged_lines.append(f"ENUMSTARTPH{m_num.group(1)}END")
        prev_is_num_item = True
    else:
        prev_is_num_item = False
    tagged_lines.append(ln)
protected = "\n".join(tagged_lines)
# Protect single-line **bold** spans so md2tex cannot pair `**` across adjacent list items
protected = re.sub(r"\*\*((?:[^\n*]|\*[^*\n]+\*)+?)\*\*", r"BOLDSTARTTOKEN\1BOLDENDTOKEN", protected)
body = convert_markdown_to_latex(protected)
body = body.replace("AMPERSANDTOKEN", r"\&")
body = body.replace("BOLDSTARTTOKEN", r"\textbf{").replace("BOLDENDTOKEN", "}")

for k, v in math_blocks.items():
    assert k in body, f"Missing math token {k}"
    body = body.replace(k, v)
assert "MATHBLOCKTOKEN" not in body

body = body.replace("\\begin{table*}", "\\begin{table}").replace("\\end{table*}", "\\end{table}")
body = body.replace("\\begin{figure*}", "\\begin{figure}").replace("\\end{figure*}", "\\end{figure}")
body = re.sub(
    r"\\(subsection|subsubsection|paragraph)(\*?)\{",
    lambda m: "\\" + ({"subsection": "section", "subsubsection": "subsection", "paragraph": "subsubsection"}[m.group(1)]) + "*{",
    body,
)

def table_layout(m: re.Match) -> str:
    t = m.group(0)
    inner = re.search(r"\\begin\{tabularx?\}(?:\{\\textwidth\})?\{[^\n]*\}\n([\s\S]*?)\\end\{tabularx?\}", t)
    if not inner:
        return t
    raw_lines = [ln.strip() for ln in inner.group(1).splitlines() if " & " in ln]
    rows = [[c.strip() for c in re.split(r"(?<!\\)&", ln.removesuffix(r"\\").strip())] for ln in raw_lines]
    if not rows or not all(len(r) == len(rows[0]) for r in rows):
        return t
    hdr = rows[0]
    n = len(hdr)
    if n == 7:
        weights, aligns = [0.31, 0.07, 0.10, 0.15, 0.16, 0.11, 0.10], ["l", "r", "r", "r", "r", "r", "r"]
    elif n == 4 and "Observable" in hdr[0]:
        weights, aligns = [0.21, 0.30, 0.31, 0.18], ["l"] * 4
    elif n == 4 and "Phenomenon" in hdr[0]:
        weights, aligns = [0.18, 0.27, 0.28, 0.27], ["l"] * 4
    elif n == 3:
        weights, aligns = [0.20, 0.42, 0.38], ["l"] * 3
    elif n == 5:
        weights, aligns = [0.28, 0.17, 0.17, 0.21, 0.17], ["l", "l", "r", "r", "r"]
    else:
        weights, aligns = [1.0 / n] * n, ["l"] * n
    spec = "".join(
        (r">{\raggedleft\arraybackslash}p{" if al == "r" else r">{\raggedright\arraybackslash}p{")
        + f"{w:.4f}\\dimexpr\\linewidth-{2*n}\\tabcolsep\\relax" + "}"
        for w, al in zip(weights, aligns)
    )
    lines = [r"\toprule", " & ".join(hdr) + r"\\", r"\midrule"]
    for r in rows[1:]:
        lines.append(" & ".join(r) + r"\\[2.5pt]")
    lines.append(r"\bottomrule")
    sz = r"\scriptsize" if n > 5 else r"\footnotesize"
    return "\n{" + sz + r"\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.18}" + "\n\\begin{longtable}{" + spec + "}\n" + "\n".join(lines) + "\n\\end{longtable}\n}\n"

body = re.sub(r"\\begin\{table\}(?:\[[^]]*\])?[\s\S]*?\\end\{table\}", table_layout, body)

def wrap_tt(m: re.Match) -> str:
    txt = re.sub(r"(?<!\\)_", r"\\_", m.group(1))
    txt = txt.replace(".", r".\allowbreak ").replace("/", r"/\allowbreak ").replace(r"\_", r"\_\allowbreak ")
    return r"{\ttfamily\small " + txt + "}"

body = re.sub(r"\\texttt\{([^{}]+)\}", wrap_tt, body)
body = re.sub(
    r"(?m)^\*?(?:\\textit\{)?(Table \d+:[^\n]+?)(?:\})?\*?\s*$",
    lambda m: r"\par\vspace{-4pt}{\footnotesize\noindent\textit{" + m.group(1).strip().rstrip("*") + r"}\par}\medskip",
    body,
)
body = body.replace(r"\texttt{\detokenize{#print axioms}}", r"{\ttfamily\small \#print axioms}")
body = re.sub(
    r"ENUMSTARTPH(\d+)END\s*\\begin\{enumerate\}(?:\[[^\]]*\])?",
    lambda m: f"\\setcounter{{enumi}}{{{int(m.group(1)) - 1}}}\\begin{{enumerate}}[start={m.group(1)}]",
    body,
)
body = re.sub(r"\\begin\{enumerate\}(?!\[start=)", r"\\setcounter{enumi}{0}\\begin{enumerate}[start=1]", body)
assert "ENUMSTARTPH" not in body, "Unconsumed ENUMSTARTPH token in body"
body = re.sub(r"\*\((Epistemic note:[^\n]*?)\)\*", r"\\textit{(\1)}", body)

def fix_leftover_italic(tex: str) -> str:
    parts = re.split(r"(\$\$[\s\S]*?\$\$|\\\[[\s\S]*?\\\]|\$[^$\n]+\$|\\begin\{longtable\}[\s\S]*?\\end\{longtable\})", tex)
    for i in range(0, len(parts), 2):
        parts[i] = re.sub(r"\*\((Epistemic note:[^*\n]+)\)\*", r"\\textit{(\1)}", parts[i])
        parts[i] = re.sub(r"(?<![\\*a-zA-Z0-9])\*([^*`\n]{2,180}?)\*(?![a-zA-Z0-9*])", r"\\textit{\1}", parts[i])
    return "".join(parts)

body = fix_leftover_italic(body)
body = re.sub(r"\*\\textit\{", r"\\textit{", body)
body = body.replace(r"\\textit{", r"\textit{")
body = re.sub(r"\\begin\{figure\}(?:\[[^]]*\])?", r"\\begin{figure}[!htbp]", body)
body = re.sub(r"\\includegraphics\[[^\]]*\]\{", r"\\includegraphics[width=0.96\\textwidth]{", body)
body = re.sub(
    r"(\\section\*\{References\}\s*\\begin\{itemize\})",
    r"\1\\setlength{\\itemsep}{1pt}\\setlength{\\parskip}{0pt}",
    body,
)
body = re.sub(
    r"\\textbf\{Keywords:\}\s*([^\n]+)",
    lambda m: r"\par\medskip{\footnotesize\sffamily\raggedright\noindent\textbf{Keywords:} " + m.group(1) + r"\par}\medskip",
    body,
)

unicode_map = {
    "α": r"\ensuremath{\alpha}", "β": r"\ensuremath{\beta}", "γ": r"\ensuremath{\gamma}",
    "δ": r"\ensuremath{\delta}", "ε": r"\ensuremath{\varepsilon}", "κ": r"\ensuremath{\kappa}",
    "λ": r"\ensuremath{\lambda}", "μ": r"\ensuremath{\mu}", "ν": r"\ensuremath{\nu}",
    "π": r"\ensuremath{\pi}", "ρ": r"\ensuremath{\rho}", "σ": r"\ensuremath{\sigma}",
    "τ": r"\ensuremath{\tau}", "φ": r"\ensuremath{\varphi}", "ω": r"\ensuremath{\omega}",
    "Ω": r"\ensuremath{\Omega}", "Λ": r"\ensuremath{\Lambda}", "Δ": r"\ensuremath{\Delta}",
    "Π": r"\ensuremath{\Pi}", "−": "-", "–": "--", "—": "---",
    "×": r"\ensuremath{\times}", "±": r"\ensuremath{\pm}", "≤": r"\ensuremath{\le}",
    "≥": r"\ensuremath{\ge}", "≠": r"\ensuremath{\ne}", "→": r"\ensuremath{\to}",
    "↦": r"\ensuremath{\mapsto}", "≈": r"\ensuremath{\approx}", "·": r"\ensuremath{\cdot}",
    "°": r"\ensuremath{^\circ}", "²": r"\ensuremath{^2}", "³": r"\ensuremath{^3}",
    "ℓ": r"\ensuremath{\ell}", "∅": r"\ensuremath{\emptyset}", "ℝ": r"\ensuremath{\mathbb{R}}",
    "ℕ": r"\ensuremath{\mathbb{N}}", "ℤ": r"\ensuremath{\mathbb{Z}}",
    "“": "``", "”": "''", "’": "'",
}
for ch, rep in unicode_map.items():
    body = body.replace(ch, rep)

body = re.sub(
    r"\bdoi:(10\.\d{4,9}/[^\s,;)]+)",
    lambda m: r"\href{https://doi.org/" + m.group(1) + r"}{doi:" + m.group(1) + "}",
    body,
)

head = rf"""\documentclass[times, twoside, onecolumn, rmabstract]{{rxiv_maker_style}}
\usepackage{{mathtools,booktabs,array,longtable,adjustbox,enumitem,etoolbox,xurl}}
\usepackage[scaled=0.86]{{zi4}}
\DisableLigatures[-]{{encoding=*,family=tt*}}
\AtBeginEnvironment{{enumerate}}{{\raggedright}}
\AtBeginEnvironment{{itemize}}{{\raggedright}}
\makeatletter
\pretocmd{{\section}}{{\setcounter{{enumi}}{{0}}}}{{}}{{}}
\pretocmd{{\subsection}}{{\setcounter{{enumi}}{{0}}}}{{}}{{}}
\makeatother
\definecolor{{linkblue}}{{RGB}}{{32,64,96}}
\hypersetup{{colorlinks=true,linkcolor=linkblue,urlcolor=linkblue,citecolor=linkblue,pdftitle={{{title}}},pdfauthor={{{author}}}}}
\setlength{{\emergencystretch}}{{3em}}
\setcounter{{secnumdepth}}{{0}}
\renewcommand{{\today}}{{{date_str}}}
\leadauthor{{Nelson}}
\makeatletter\titlespacing*{{\subsection}}{{0pc}}{{1.2ex \@plus2pt \@minus1pt}}{{0.45em}}\makeatother
\begin{{document}}
\renewcommand{{\today}}{{{date_str}}}
\onecolumn
\title{{{title}}}
\shorttitle{{Wavetime: local ticks, GR, black holes, coupling, and cosmology}}
\author[1,\Letter]{{{author}}}
\affil[1]{{Independent researcher (\href{{mailto:{email}}}{{{email}}})}}
\maketitle
"""

OUT.mkdir(parents=True, exist_ok=True)
shutil.copy2(ARXIV_SRC / "rxiv_maker_style.cls", OUT / "rxiv_maker_style.cls")
shutil.copytree(ROOT / "FIGURES", OUT / "FIGURES", dirs_exist_ok=True)
tex_src = head + body + "\n\\end{document}\n"
(OUT / "Draft.tex").write_text(tex_src, encoding="utf-8")
shutil.copy2(OUT / "Draft.tex", ARXIV_SRC / "Draft.tex")

for i in range(3):
    r = subprocess.run(
        ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error", "Draft.tex"],
        cwd=OUT,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        errors="replace",
    )
    if r.returncode != 0:
        print(f"pdflatex pass {i+1} FAILED:\n" + r.stdout[-3500:])
        raise SystemExit(r.returncode)

log_txt = (OUT / "Draft.log").read_text(encoding="utf-8", errors="replace")
overfull = re.findall(r"Overfull \\hbox.*", log_txt)
undef = re.findall(r"LaTeX Warning:.*undefined.*", log_txt)
missing = re.findall(r"Missing character:.*", log_txt)
errs = re.findall(r"^! .*", log_txt, re.M)
shutil.copy2(OUT / "Draft.pdf", ROOT / "Draft.pdf")
from pypdf import PdfReader  # noqa: E402
rdr = PdfReader(str(ROOT / "Draft.pdf"))
print(f"PDF built: {ROOT / 'Draft.pdf'} ({len(rdr.pages)} pages, {(ROOT / 'Draft.pdf').stat().st_size} bytes)")
print(f"LOG CHECK: errors={len(errs)}, overfull_hbox={len(overfull)}, undefined={len(undef)}, missing_char={len(missing)}")
