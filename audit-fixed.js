// Exact enumeration for A5. Node.js 18+. No catalogue or structure used.
function audit(n,s,log=console.log){
const k=s/2,m=k-1,N=n%2?Math.max(n+k-2,4*k-2):n+k-2
if(!Number.isInteger(n)||!Number.isInteger(k)||k<3||n<s||N>12)throw Error("require n>=s=2k>=6, N<=12")
const pc=new Uint8Array(1<<N)
for(let i=1;i<pc.length;i++)pc[i]=1+pc[i&(i-1)]
const id=x=>31-Math.clz32(x&-x), flip=(g,i,j)=>{g[i]^=1<<j;g[j]^=1<<i}
const comp=g=>g.map((r,i)=>r^((1<<g.length)-1)^(1<<i))
function paths(g,h){
  // Pairs joined by simple paths on h vertices.
  let p=Array(g.length).fill(0)
  if(g.length<h)return p
  let full=(1<<g.length)-1,todo
  function walk(u,rem,d){
    let a=g[u]&rem
    if(d===1){todo&=~a;return}
    for(;a&&todo;a&=a-1){
      let r=rem^(a&-a)
      if(todo&r)walk(id(a),r,d-1)
    }
  }
  for(let i=0;i<g.length-1;i++){
    let pool=full&(-2<<i);todo=pool
    walk(i,full^(1<<i),h-1)
    for(let a=pool^todo;a;a&=a-1)flip(p,i,id(a))
  }
  return p
}
function independent(g,S){
  for(let t=S;t;t&=t-1) if(g[id(t)]&S)return false
  return true
}
function keys(g){
  return g.map(r=>{
    let sum=0,tr=0
    for(let t=r;t;t&=t-1){let b=g[id(t)];sum+=pc[b];tr+=pc[b&r]}
    return (pc[r]<<18)+(sum<<9)+tr
  })
}
// Keys only index candidates. All adjacencies are checked under a bijection.
// Twin images are interchangeable by transposition, with multiplicities.
function iso(A,B,count=false){
  const {g,key}=A,b=B.g,z=g.length,can=[],ord=[],im=[]
  for(let i=0;i<z;i++){
    let c=0
    for(let j=0;j<z;j++)if(key[i]===B.key[j])c|=1<<j
    if(!c)return 0
    can.push(c);ord.push(i)
  }
  ord.sort((i,j)=>pc[can[i]]-pc[can[j]])
  function walk(d,free){
    if(!free)return 1
    let u=ord[d],C=can[u]&free,total=0
    for(let t=0;t<d;t++)C&=g[u]&(1<<ord[t])?b[im[t]]:~b[im[t]]
    while(C){
      let v=id(C),factor=1;C&=C-1;im[d]=v
      for(let p=C;p;p&=p-1){
        let w=id(p)
        if(!((b[v]^b[w])&~((1<<v)|(1<<w)))){C^=1<<w;factor++}
      }
      let a=walk(d+1,free^(1<<v))
      if(!count&&a)return 1
      total+=a*factor
    }
    return total
  }
  return walk(0,(1<<z)-1)
}
function add(T,g){
  let key=keys(g),code=key.slice().sort((a,b)=>a-b).join(','),A={g,key,best:-1}
  let list=T.get(code)
  if(!list)T.set(code,list=[])
  for(let b of list)if(iso(A,b))return b
  list.push(A);return A
}
function weight(A){
  let t=1
  for(let j=2;j<=N;j++)t*=j
  return t/iso(A,A,true)
}
// Every ordinary colouring arises by adding a minimum red degree vertex
// to an ordinary colouring on one fewer vertex. Try all inverse steps.
let L=[[]]
log('n='+n+' s='+s+' N='+N)
for(let t=0;t<N;t++){
  let T=new Map(),next=[],full=(1<<t)-1
  for(let g of L){
    let d=t,low=0
    for(let row of g)d=Math.min(d,pc[row])
    for(let i=0;i<t;i++)if(pc[g[i]]===d)low|=1<<i
    let r=paths(g,n-1),b=paths(comp(g),s-1)
    for(let A=0;A<=full;A++){
      if(pc[A]>d+1||(pc[A]===d+1&&(low&~A)))continue
      if(!independent(r,A)||!independent(b,full^A))continue
      let z=g.slice();z.push(0)
      for(let a=A;a;a&=a-1)flip(z,t,id(a))
      if(add(T,z).g===z)next.push(z)
    }
  }
  L=next;log('order '+(t+1)+' ordinary orbits '+L.length)
}
const table=new Map(),coeff=[],full=(1<<N)-1,F=Array(N).fill(0)
for(let R of L){
  let red=[],bad=paths(R,n-1),mult=weight({g:R,key:keys(R)})
  for(let a=0;a<=full;a++)if(independent(bad,a))red.push(a)
  // The red endpoint of a cover is uniquely determined by making all
  // wild edges red. Add blue permissions in ascending edge order.
  function extend(B,start,j){
    coeff[j]=(coeff[j]||0)+mult
    let forbidden=paths(B,s-1),best=0
    for(let a of red){
      if(pc[a]>best)best=pc[a]
      let pool=full^a
      for(let b=pool;b;b=(b-1)&pool)
        if(pc[b]+pc[a]>best&&independent(forbidden,b))best=pc[b]+pc[a]
    }
    let f=add(table,F.slice());f.best=Math.max(f.best,best)
    let banned=paths(B,s)
    for(let u=Math.floor(start/N);u<N;u++)for(let v=Math.max(u+1,start-u*N);v<N;v++)
      if(!((B[u]|banned[u])&(1<<v))){
        flip(B,u,v);flip(F,u,v);extend(B,u*N+v+1,j+1);flip(B,u,v);flip(F,u,v)
      }
  }
  extend(comp(R),0,0)
}

// Test the formula only after the exhaustive search.
const support=g=>g.filter(Boolean).length,edges=g=>g.reduce((x,y)=>x+pc[y],0)/2
function parts(g){
  let rem=0,L=[]
  for(let i=0;i<N;i++)if(g[i])rem|=1<<i
  while(rem){
    let t=rem&-rem,p=0
    while(t){p|=t&-t;t=(t|g[id(t)])&~p}
    L.push(p);rem&=~p
  }
  return L
}
const rank=g=>support(g)-parts(g).length
function predict(f){
  let e=edges(f),h=support(f),r=rank(f)
  if(n%2&&n<=3*k&&e<=1)return 2*k
  if(n%2&&n<3*k)return -1
  if(h<=m)return m+3
  if(r<=m)return m+2
  if(r>m+1)return -1
  let bridge=false
  for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)if(f[i]&(1<<j)){
    let a=f.slice();flip(a,i,j)
    if(rank(a)===m){
      bridge=true
      if(support(a)===m+1)return m+2
    }
  }
  if(!bridge)return -1
  for(let p of parts(f))if(pc[p]===m){
    let d=0
    for(let t=p;t;t&=t-1)d+=pc[f[id(t)]]
    if(e-d/2===2)return m+2
  }
  return m+1
}
let hist={},shapes={},dif=0,total=0
for(let list of table.values())for(let f of list){
  let w=weight(f),a=f.best,p=predict(f.g)
  hist[a]=(hist[a]||0)+w;shapes[a]=(shapes[a]||0)+1;total+=w
  if(a!==p)dif++
  if(N===7||a!==p){
    let E=[]
    for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)if(f.g[i]&(1<<j))E.push(i+'-'+j)
    log('actual='+a+' predicted='+p+' weight='+w+' edges: '+E.join(' '))
  }
}
log('coefficients '+coeff.join(' ')+'   total '+coeff.reduce((x,y)=>x+y,0))
log('D shapes '+JSON.stringify(shapes)+' labelled '+JSON.stringify(hist)+'   total '+total)
log('mismatched shapes '+dif)
return dif
}

// Exact labelled counts by maximum safe degree. No orbit search.
function spectrum(n,s){
  const k=s/2,m=k-1,odd=n%2===1,N=odd?Math.max(4*k-2,n+k-2):n+k-2
  if(!Number.isInteger(k)||k<3||n<s||!Number.isInteger(n))throw Error('domain')
  const C=(a,b)=>{
    if(b<0||b>a)return 0n
    let v=1n
    for(let i=1;i<=b;i++)v=v*BigInt(a+1-i)/BigInt(i)
    return v
  }
  const all=j=>2n**C(j,2)
  const c=[0n],b=[0n],q=[1n],branch=[]
  for(let j=1;j<=k+1;j++){
    c[j]=q[j]=all(j)
    for(let i=1;i<j;i++)c[j]-=C(j-1,i-1)*c[i]*all(j-i)
    for(let i=0;i<j;i++)q[j]-=C(j,i)*q[i]
    b[j]=c[j]
    for(let a=1;a<j;a++){
      let t=j-a,v=0n
      for(let h=1;h<=t;h++)v+=C(t-1,h-1)*BigInt(a*h)*c[h]*branch[a][t-h]
      branch[a][t]=v
      b[j]-=C(j-1,a-1)*b[a]*v
    }
    branch[j]=[1n]
  }
  function byRank(w){
    let A=[Array(k+1).fill(0n)];A[0][0]=1n
    for(let t=1;t<=N;t++){
      A[t]=Array(k+1).fill(0n)
      for(let r=0;r<=k;r++)
        for(let j=1;j<=Math.min(t,r+1);j++)A[t][r]+=C(t-1,j-1)*w[j]*A[t-j][r+1-j]
    }
    return A[N]
  }
  const A=byRank(c),B=byRank(b)
  let low=A.slice(0,k).reduce((a,b)=>a+b),top=0n,leaves=0n
  for(let t=0;t<=m;t++)top+=C(N,t)*q[t]
  for(let i=1;i<=k;i++)leaves+=(i%2?1n:-1n)*C(k+1,i)*BigInt(k+1-i)**BigInt(i)*c[k+1-i]
  let special=C(N,k+1)*leaves+C(N,k+2)*C(k+2,2)*c[k]
  let path=C(m+3,3)*3n*c[m]
  if(m===2)path=0n
  if(m===3)path-=C(6,3)*9n/2n
  special+=C(N,m+3)*path+C(N,m+4)*C(m+4,4)*3n*c[m]/(m===2?3n:1n)
  const result={[m+1]:A[k]-B[k]-special,[m+2]:low-top+special,[m+3]:top}
  if(odd&&n<=3*k){
    const T=1n+C(N,2)
    if(n<3*k)return {[2*k]:T}
    result[m+3]-=T;result[2*k]=T
  }
  return result
}

function testCounts(spec,log=console.log){
  // A separate bounded check. Enumerate all connected labelled components
  // on <=7 vertices by edge subsets. Test bridge status by deleting edges.
  const types=[]
  for(let j=2;j<=7;j++){
    let e=[]
    for(let i=0;i<j;i++)for(let t=i+1;t<j;t++)e.push([i,t])
    let g=Array(j).fill(0),T=new Map()
    function flip(i){let [x,y]=e[i];g[x]^=1<<y;g[y]^=1<<x}
    function connected(){
      let visited=0,active=1
      while(active){
        visited|=active&-active;active=(active|g[31-Math.clz32(active&-active)])&~visited
      }
      return visited===(1<<j)-1
    }
    for(let a=1;a<(1<<e.length);a++){
      flip(31-Math.clz32(a&-a)) // binary-reflected Gray code
      if(!connected())continue
      let leaf=g.some(t=>!(t&(t-1))),bridge=leaf,E=0
      for(let i=0;i<e.length;i++){
        let [x,y]=e[i]
        if(g[x]&(1<<y)){
          E++
          if(!bridge){flip(i);bridge=!connected();flip(i)}
        }
      }
      let key=JSON.stringify([leaf,bridge,E])
      if(!T.has(key))T.set(key,{j,leaf,bridge,E,amount:0n})
      T.get(key).amount++
    }
    types.push(...T.values())
  }
  const fac=n=>n<2?1n:BigInt(n)*fac(n-1)
  for(let s of [6,8,10,12])for(let n of [s,s+2,s+6]){
    let k=s/2,m=k-1,N=n+k-2,total={},L=[]
    function dfs(first,r,h,amount,div,E){
      if(h>N||r>k)return
      if(r<k||L.some(t=>t.bridge)){
        let D=k+1
        if(h<=m)D=k+2
        else if(r===k){
          const A=(L.length===1&&L[0].leaf)||(L.length===2&&L.some(t=>t.j===2))
          const B=L.some(t=>t.j===m&&E-t.E===2)
          if(!A&&!B)D=k
        }
        total[D]=(total[D]||0n)+fac(N)*amount/(fac(N-h)*div)
      }
      if(r===k)return
      for(let i=first;i<types.length;i++){
        let t=types[i]
        if(r+t.j-1>k)break
        L.push(t)
        dfs(i,r+t.j-1,h+t.j,amount*t.amount,div*fac(t.j)*BigInt(L.filter(u=>u===t).length),E+t.E)
        L.pop()
      }
    }
    dfs(0,0,0,1n,1n,0)
    let f=spec(n,s)
    for(let a=k;a<=k+2;a++)if(f[a]!== (total[a]||0n))throw Error('count mismatch')
    log(n+','+s+' '+String(Object.entries(f))+' OK')
  }
}

// Audited version. Coefficients and evaluations use exact integers.
// Number arguments are allowed when the result fits in a safe integer.
// Pass a BigInt for w to obtain an exact BigInt result of any size.
function coversAt(n,s,w) {
 if(!Number.isSafeInteger(n)||!Number.isSafeInteger(s)||s<6||s%2||n<s)
   throw Error('require integer n >= s = 2k >= 6')
 const asBig=typeof w==='bigint'
 if(!asBig&&!Number.isSafeInteger(w))throw Error('require integer weight w')
 w=BigInt(w)
 const k=s/2,m=k-1,q=n-1,N=q+m,a=1n+w,b=2n+w
 const C=(t,i)=>{
    if(i<0||i>t)return 0n
    let z=1n
    for(let j=1;j<=i;j++)z=z*BigInt(t+1-j)/BigInt(j)
    return z
 }
 const from=z=>{
    if(asBig)return z
    if(!Number.isSafeInteger(Number(z)))throw Error('use BigInt for w')
    return Number(z)
 }
 // Exceptional partition multiplicities and type III. The independent
 // C# search certifies these coefficients; no such input to audit().
 if(n===6)return from(34104n+w*(93912n+w*(86100n+w*(28770n+2100n*w))))
 const T=C(4*k-2,2*k-1)*(1n+a*BigInt(2*k-1)**2n)/2n
 if(n%2&&n<3*k)return from(T)
 let A=[1n],H=[0n],D=[1n]
 for(let j=1;j<=m;j++){
   A[j]=b**C(j,2);H[j]=A[j];D[j]=0n
   for(let i=1;i<j;i++)H[j]-=C(j-1,i-1)*H[i]*A[j-i]
   for(let i=1;i<=j;i++)D[j]+=C(j-1,i-1)*H[i]*(1n+BigInt(q)*(b**BigInt(i)-1n))*D[j-i]
 }
 const Z=(n===s?2n:1n)*C(N,m)*((1n+a*C(q,2))*D[m]+BigInt(q)*A[m]*a*a*BigInt(q-1)*C(q-1,2))
 return from(Z+(n%2&&n===3*k?T:0n))
}

// Run the two independent searches first, then compare labelled counts.
const cases=[[6,6],[7,6],[8,6],[9,6],[10,6],[11,6],[8,8],[10,8]]
for(const [n,s] of cases){
  const lines=[]
  const d=audit(n,s,x=>{lines.push(x);console.log(x)})
  if(d)throw Error('D mismatch')
  const p=spectrum(n,s)
  const h=JSON.parse(lines.at(-2).match(/labelled (.+)   total/)[1])
  for(const j of new Set([...Object.keys(h),...Object.keys(p)]))
    if(BigInt(h[j]??0)!==(p[j]??0n))throw Error('spectrum mismatch')
  const coeff=lines.at(-3).match(/^coefficients (.*?) +total /)[1].split(' ').map(BigInt)
  const k=s/2,N=n%2?Math.max(4*k-2,n+k-2):n+k-2
  for(let w=0n;w<=BigInt(N*(N-1)/2);w++){
    const poly=coeff.reduceRight((sum,c)=>sum*w+c,0n)
    if(poly!==coversAt(n,s,w))throw Error('cover polynomial mismatch')
  }
  console.log('PASS',n,s)
}
testCounts(spectrum)

// Additional exact recurrence checks. These four enumerations are in Audit.cs.
for(const [n,s,counts,all] of [
 [9,8,{8:92},169884n],[11,8,{8:92},169884n],
 [12,8,{4:315315,5:4720716,6:1548},1414350756n],
 [10,10,{5:11475750,6:71606535,7:30538},145951681590n]
]){
 const actual=spectrum(n,s)
 for(const d of new Set([...Object.keys(counts),...Object.keys(actual)]))
   if(BigInt(counts[d]??0)!==(actual[d]??0n))throw Error('additional spectrum mismatch')
 if(coversAt(n,s,1n)!==all)throw Error('additional count mismatch')
 console.log('RECURRENCE PASS',n,s)
}
console.log('C6 C6',coversAt(6,6,0),coversAt(6,6,1))

