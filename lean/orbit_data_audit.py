#!/usr/bin/env python3
"""Reconcile the 127 literal Lean certificate inputs with eight original orbit logs.
Does not run or establish correctness of the historical search."""
import ast,hashlib,re,sys
from pathlib import Path
root=Path(__file__).resolve().parent
cases=((6,6),(7,6),(8,6),(9,6),(10,6),(11,6),(8,8),(10,8))
rows=weight=0
for n,s in cases:
    p=root/f'orbit-input-{n}-{s}.txt'
    text=(root/f'A5OrbitDegrees{n}x{s}.lean').read_text()
    if hashlib.sha256(p.read_bytes()).hexdigest() not in text:
        raise RuntimeError(f'{p.name}: digest disagrees with the linked source')
    raw=p.read_text()
    N=int(re.search(r'^n=\d+ s=\d+ N=(\d+)',raw,re.M)[1])
    actual=[]
    for line in raw.splitlines():
        if not line.startswith('F '):continue
        _,d,w,*E=line.split()
        masks=[0]*N
        for e in E:
            x,y=sorted(map(int,e.split('-')))
            if not 0<=x<y<N or (masks[x]>>y)&1:raise RuntimeError(e)
            masks[x]|=1<<y
        while masks and masks[-1]==0:masks.pop()
        actual.append((masks,int(d),int(w)))
    cert=re.search(rf'def Hist{n}x{s}:List \(List Nat × Nat × Nat\):=(\[.*?\])\ntheorem',text,re.S)
    if not cert or actual!=ast.literal_eval(cert[1]):raise RuntimeError((n,s))
    rows+=len(actual);weight+=sum(v[2] for v in actual)
if (rows,weight)!=(127,1972539):raise RuntimeError((rows,weight))
print(f'PASS: {rows} literal graph, degree and recorded weight tuples match the historical input files; recorded weights total {weight}.')

