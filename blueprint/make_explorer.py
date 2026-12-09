#!/usr/bin/env python3
"""Write docs/dag-explorer.html: an offline page for browsing the whole dependency graph.

It shows all the nodes of blueprint/dag.json (the 751 nodes that the nine targets depend on),
where the blueprint proper shows only the top two levels.

Usage:  python3 blueprint/make_explorer.py
"""
import collections
import datetime
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REPO_URL = (HERE / "repo_url.txt").read_text().strip()

data = json.loads((HERE / "dag.json").read_text(encoding="utf-8"))
nodes, edges = [], set()
for n in data["nodes"]:
    lean = n.get("lean") or {}
    path = ROOT / (lean["module"].replace(".", "/") + ".lean") if lean.get("module") else None
    in_repo = bool(path) and path.is_file()
    if n.get("status") == "mathlib":
        status = "mathlib"
    elif n.get("status") == "conjunction":
        status = "combined"
    elif in_repo:
        status = "stated" if n["kind"] == "definition" else "body"
    elif n.get("status") == "blocked":
        status = "blocked"
    else:
        status = "planned"
    for dep in n["stmt_deps"]:
        edges.add((n["id"], dep, "statement"))
    for dep in n["proof_deps"] + [u for step in n["proof"] for u in step["uses"]]:
        edges.add((n["id"], dep, "proof"))
    source = n["source"]
    nodes.append({
        "id": n["id"], "kind": n["kind"], "target": bool(n.get("target")), "status": status,
        "recordedStatus": n.get("status", ""), "statement": n["statement"],
        "source": (source["document"] + ": " if source["document"] else "") + source["place"],
        "proof": [step["step"] for step in n["proof"]], "blocked": "",
        "module": lean.get("module", "") if in_repo else (n.get("mathlib", "") and "Mathlib"),
        "declaration": ", ".join(lean.get("declarations", [])) if in_repo else n.get("mathlib", ""),
        "proofNote": "", "owner": "", "claimedSince": "",
        "link": f"{REPO_URL}/blob/main/{path.relative_to(ROOT)}" if in_repo else "",
    })
ids = {n["id"] for n in nodes}
snapshot = {
    "project": "cattrace",
    "generated": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
    "commit": "",
    "nodes": nodes,
    "edges": [{"from": a, "to": b, "type": t} for a, b, t in sorted(edges) if a in ids and b in ids and a != b],
    "counts": dict(collections.Counter(n["status"] for n in nodes)),
    "warnings": [], "merged": 0,
}
encoded = json.dumps(snapshot, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
html = (HERE / "explorer-template.html").read_text(encoding="utf-8").replace("__SHEAF_SNAPSHOT__", encoded)
out = ROOT / "docs" / "dag-explorer.html"
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text(html, encoding="utf-8")
print(f"{out.relative_to(ROOT)}: {len(nodes)} nodes, {len(snapshot['edges'])} links, {snapshot['counts']}")
