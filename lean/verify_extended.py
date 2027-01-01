"""Standalone clean kernel check using the official Lean 4.19.0 release and Python 3."""
import os, pathlib, re, shutil, subprocess, tempfile
p=pathlib.Path(__file__).resolve().parent
v=subprocess.check_output(["lean","--version"],text=True)
if "version 4.19.0," not in v: raise SystemExit("Expected Lean 4.19.0")
print(v.strip(),flush=True)
modules=[]
for name in (p/"module-order-extended.txt").read_text().split():
 if name.startswith("@"): modules += (p/name[1:]).read_text().split()
 else: modules += [name]
if len(modules)!=len(set(modules)):raise SystemExit("Repeated module")
stdlib={"Std"}
expected={"A5.SixCert.impossible","A5.SixCert.ordinarySixProved","A5.partitionFromStart","A5.sixPartitionFromStart","A5.mainFromRawPartitions"}
expected.update({"A5.SevenCert.impossible","A5.sevenRawPartition","A5.sixDiagonalComplete","A5.mainFromResidual","A5.alternatingBlueCycle","A5.externalUnionBound","A5.redBipartiteBalanced","A5.blueBipartiteRaw","A5.shortCycleOutside"})
expected.update({"A5.unequalRaw","A5.noTwoUnequal","A5.diagonalSmallRaw","A5.mainFromCycleInputs"})
checked=set()
with tempfile.TemporaryDirectory(prefix="lean-a5-") as work:
 out=pathlib.Path(work)
 for module in modules:
  src=p/(module+".lean"); s=src.read_text(encoding="utf-8")
  if re.search(r"\b(sorry|admit|native_decide|sorryAx|ofReduceBool)\b|^\s*axiom\s",s,re.M): raise SystemExit("Rejected marker: "+module)
  if set(re.findall(r"^import\s+(\S+)",s,re.M))-stdlib:raise SystemExit("Unexpected module import: "+module)
  shutil.copy2(src,out/src.name)
  run=subprocess.run(["lean","-j2","-s65536","-DwarningAsError=true","-o",module+".olean",module+".lean"],cwd=out,env={**os.environ,"LEAN_PATH":str(out)},capture_output=True,text=True,encoding="utf-8")
  if run.returncode or "warning:" in run.stdout or "error:" in run.stdout or run.stderr.strip(): raise SystemExit(run.stdout+run.stderr)
  for k,deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",run.stdout):
   if set(deps.split(", "))-{"propext","Classical.choice","Quot.sound"}:raise SystemExit(k+": "+deps)
   checked.add(k)
  stdlib.add(module)
  print(module+" OK",flush=True)
if not expected<=checked:raise SystemExit("Missing axiom audit: "+repr(expected-checked))
print("PASS: all modules rebuilt from source. All six-diagonal and finite-certificate proofs are closed. General theorem still needs near-cycle input for unequal lengths and partition input on the larger diagonal.")


