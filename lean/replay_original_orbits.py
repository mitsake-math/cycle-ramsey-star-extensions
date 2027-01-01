from pathlib import Path
import hashlib,shutil,subprocess,tempfile,json,os
base=Path(__file__).resolve().parent
record=json.loads((base/'original-orbit-replay-all22.json').read_text())
if hashlib.sha256((base/'original-orbit-Audit.cs').read_bytes()).hexdigest()!=record['source_sha256']:raise RuntimeError('source mismatch')
with tempfile.TemporaryDirectory() as tmp:
 p=Path(tmp)
 for f in ['Audit.cs','Program.cs','NuGet.Config','Orbit.csproj']:shutil.copy2(base/('original-orbit-'+f),p/f)
 env={**os.environ,'DOTNET_CLI_TELEMETRY_OPTOUT':'1','DOTNET_NOLOGO':'1','DOTNET_CLI_HOME':str(p/'home')}
 subprocess.run(['dotnet','build','--configuration','Release','--nologo','--configfile','NuGet.Config','-p:UseSharedCompilation=false','-m:1'],cwd=p,env=env,check=True)
 for row in record['rows']:
  n,s,N=(row[k] for k in ['n','s','N']);f=base/f'orbit-input-{n}-{s}.txt'
  out=subprocess.check_output(['dotnet',str(p/'bin/Release/net8.0/Orbit.dll'),str(n),str(s),str(N)],cwd=p,env=env)
  if out.splitlines()!=f.read_bytes().splitlines():raise RuntimeError((n,s))
  print('PASS original C# replay:',n,s,N,flush=True)
