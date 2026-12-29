$ErrorActionPreference = 'Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'Audit.cs') -CompilerOptions '/optimize'
$cases=@('3 3 5','4 4 5','4 3 6','5 4 6','5 5 8','6 4 6','7 4 7','8 4 8','6 6 7','7 6 10','8 6 9','9 6 10','8 8 10','10 6 11')
$cases+=@('9 4 9','10 4 10','11 6 12','10 8 12','9 8 14','11 8 14','10 10 13','12 8 14')
if ($args.Count -gt 0) { $cases=$args }
foreach($case in $cases) {
  $n,$s,$Nold = $case.Split(' ')
  $timer=[Diagnostics.Stopwatch]::StartNew()
  $res=[CycleAudit]::Run($n,$s,$Nold)
  [IO.File]::WriteAllText((Join-Path $PSScriptRoot "run-$n-$s.txt"),$res)
  Write-Output ($res.Split([Environment]::NewLine) | Where-Object {$_ -match '^n=|^total=|^D='})
  Write-Output ($timer.Elapsed.TotalSeconds)
}
