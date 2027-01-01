"""Standalone audit. Requires Python 3.9+ and Lean 4.19.0 on PATH."""
from pathlib import Path
from subprocess import run
import re
import sys

here = Path(__file__).resolve().parent
def lean(*args):
    p = run(["lean", *args], cwd=here, capture_output=True, encoding="utf-8")
    if p.returncode:
        sys.exit(p.stdout + p.stderr)
    if p.stderr.strip():
        sys.exit(p.stderr)
    return p.stdout

def audit(log):
    if "error:" in log or "warning:" in log:
        sys.exit(log)
    names = {}
    for line in log.splitlines():
        m = re.fullmatch(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if m:
            name, _, deps = m.groups()
            if name in names or not name.startswith("A5.") or name.startswith("A5.A5."):
                sys.exit("Unexpected theorem name " + name)
            names[name] = set(deps.split(", ")) if deps else set()
            if names[name] - {"propext", "Classical.choice", "Quot.sound"}:
                sys.exit("Unexpected axiom in " + line)
    if len(names) != 105 or "A5.mainConditional" not in names:
        sys.exit(f"Unexpected audit coverage ({len(names)} results)")
    if any(names[f"A5.Table.row{i:02d}"] for i in range(1,13)):
        sys.exit("Nonempty axiom report in the table")
    return names

version = lean("--version").strip()
print(version, flush=True)
if "version 4.19.0," not in version:
    sys.exit("Expected Lean 4.19.0")
source = (here/"A5.lean").read_text(encoding="utf-8")
if re.search(r"\b(sorry|admit|native_decide|sorryAx)\b|^\s*axiom\s", source, re.M):
    sys.exit("Disallowed source marker")
if re.findall(r"^import\s+(.+)$",source,re.M) != ["Std"]:
    sys.exit("Unexpected import")
current = audit(lean("-DwarningAsError=true", "A5.lean"))
if current != audit((here/"lean.log").read_text(encoding="utf-8")):
    sys.exit("Axiom reports differ from archive")
print(f"PASS: {len(current)} axiom reports, {sum(not x for x in current.values())} empty.")
print("A5.mainConditional: " + ", ".join(sorted(current["A5.mainConditional"])))
print("The explicit A5.Inputs hypotheses are still required.")
