"""Standalone clean kernel check using the official Lean 4.19.0 release and Python 3."""
import os, pathlib, re, shutil, subprocess, tempfile
p=pathlib.Path(__file__).resolve().parent
v=subprocess.check_output(["lean","--version"],text=True)
if "version 4.19.0," not in v: raise SystemExit("Expected Lean 4.19.0")
print(v.strip(),flush=True)
modules=["A5"]+(p/"certmodules.txt").read_text().split()+["A5Six","A5Partition","A5Blocked","A5Accessible","A5Interior","A5Raw","A5SixShape","A5RawSix","A5Audit"]
stdlib={"Std"}
expected={"A5.SixCert.impossible","A5.SixCert.ordinarySixProved","A5.partitionFromStart","A5.sixPartitionFromStart","A5.mainFromRawPartitions"}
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
print("PASS: all modules rebuilt from source. No assumed finite solver; general and diagonal raw partition hypotheses remain.")
