#!/usr/bin/env python3
"""Inventory of a Wavetime lean4export NDJSON export (independent of the kernels that check it).

usage: inventory.py EXPORT.ndjson OUT.json   (run from release/)
Counts declarations by kind, lists every axiom, flags unsafe/partial definitions, and resolves every
`Wavetime.*` declaration reference in Draft.md against the exported (kernel-checked) declarations.
"""
import json, re, sys
from pathlib import Path

src, out = Path(sys.argv[1]), Path(sys.argv[2])
draft_path = Path(sys.argv[3]) if len(sys.argv) > 3 else Path("Draft.md")

names = {0: ""}
kinds = {}
axioms = []
decls = {}
unsafe = []
for line in src.open():
    o = json.loads(line)
    if "in" in o:
        p = names[o["str"]["pre"]] if "str" in o else names[o["num"]["pre"]]
        s = o["str"]["str"] if "str" in o else str(o["num"]["i"])
        names[o["in"]] = (p + "." + s) if p else s
        continue
    for k in ("axiom", "def", "opaque", "thm", "quot"):
        if k in o:
            n = names[o[k]["name"]]
            kinds[k] = kinds.get(k, 0) + 1
            decls[n] = k
            if k == "axiom":
                axioms.append(n)
            if o[k].get("isUnsafe") or o[k].get("safety") in ("unsafe", "partial"):
                unsafe.append(n)
    if "inductive" in o:
        for part, key in (("types", "inductive"), ("ctors", "ctor"), ("recs", "rec")):
            for v in o["inductive"][part]:
                n = names[v["name"]]
                kinds[key] = kinds.get(key, 0) + 1
                decls[n] = key
                if v.get("isUnsafe"):
                    unsafe.append(n)

draft = draft_path.read_text(encoding="utf-8")
cited = sorted(set(re.findall(r"\b(Wavetime\.[A-Za-z_][A-Za-z0-9_.]*)", draft)))
unresolved = [c for c in cited if c not in decls]
res = dict(
    export=str(src.name),
    export_bytes=src.stat().st_size,
    declarations=len(decls),
    by_kind=kinds,
    axioms=sorted(axioms),
    unsafe_or_partial=unsafe,
    project_declarations=sum(1 for n in decls if n.startswith("Wavetime.")),
    project_theorems=sum(1 for n, k in decls.items() if n.startswith("Wavetime.") and k == "thm"),
    cited_declarations=len(cited),
    cited_unresolved=unresolved,
    sorry_axiom_present="sorryAx" in decls,
    native_decide_axiom_present="Lean.ofReduceBool" in decls or "Lean.trustCompiler" in decls,
)
out.write_text(json.dumps(res, indent=1) + "\n", encoding="utf-8")
print(json.dumps(res, indent=1))
