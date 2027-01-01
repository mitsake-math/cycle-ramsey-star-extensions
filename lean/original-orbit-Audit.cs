// Exhaustive graph search for the A5 audit. PowerShell 7 / .NET 8.
// Each bit in g[i] represents a neighbour of i. No family or orbit list is input.
using System;
using System.Linq;
using System.Numerics;
using System.Collections.Generic;
using System.Text;

public static class CycleAudit {
 static int pc(int x)=>BitOperations.PopCount((uint)x);
 static int ix(int x)=>BitOperations.TrailingZeroCount((uint)x);
 static long fact(int n){long v=1;for(int i=2;i<=n;i++)v*=i;return v;}
 static int[] Inv(int[] g){int u=(1<<g.Length)-1;int[] b=new int[g.Length];for(int i=0;i<g.Length;i++)b[i]=u^g[i]^(1<<i);return b;}
 static void flip(int[] g,int i,int j){g[i]^=1<<j;g[j]^=1<<i;}
 // Does a simple path with exactly t edges exist between these vertices?
 static bool Path(int[] g,int a,int b,int avail,int t){
    if(t==1)return (g[a]&(1<<b))!=0;
    int next=g[a]&avail;
    if(t==2)return (next&g[b])!=0;
    if((avail&g[b])==0)return false;
    if(pc(next)>pc(g[b]&avail)){int z=b;b=a;a=z;next=g[a]&avail;}
    for(;next!=0;next&=next-1)if(Path(g,ix(next),b,avail^(next&-next),t-1))return true;
    return false;
 }
 // Independent sets of endpoint conflicts encoded as bools. Use subset DP
 // for the largest valid subset of each available colour-neighbourhood.
 static bool[] Free(int[] g,int cycle){
    int n=g.Length, all=(1<<n)-1;
    int[] conflict=new int[n];
    if(n>=cycle-1)for(int i=0;i<n;i++)for(int j=0;j<i;j++)
      if(Path(g,i,j,all^(1<<i)^(1<<j),cycle-2))flip(conflict,i,j);
    bool[] ok=new bool[all+1];ok[0]=true;
    for(int u=1;u<=all;u++)ok[u]=ok[u&(u-1)] && (u&conflict[ix(u)])==0;
    return ok;
 }
 static int[] Alpha(bool[] ok){
    var a=new int[ok.Length];
    for(int i=1;i<ok.Length;i++){
       if(ok[i])a[i]=pc(i);
       else for(int k=i;k!=0;k&=k-1)a[i]=Math.Max(a[i],a[i^(k&-k)]);
    }return a;
 }
 // Ordered pair of graphs. Coloured degrees and sums of neighbouring
 // degrees only filter candidates. Compare both full relations recursively.
 class Obj {
   public int[] g,f; public long[] tag; public ulong key; public int best=-1;
   public Obj(int[] G,int[] F=null){
     g=G;f=F;int n=g.Length;tag=new long[n];
     for(int i=0;i<n;i++){
        int sum=0,tri=0,deg2=0;
        for(int a=g[i];a!=0;a&=a-1){int j=ix(a);sum+=pc(g[j]);tri+=pc(g[j]&g[i]);deg2+=pc(g[j])*pc(g[j]);}
        tag[i]=pc(g[i])+16L*(F==null?0:pc(F[i]))+256L*sum+65536L*tri+16777216L*deg2;
        unchecked {ulong t=(ulong)tag[i]+27;key+=t*(t+73)*(t+59)*(t+173);}
     }
   }
   public long Iso(Obj h,bool count=false){
     if(key!=h.key)return 0;
     int n=g.Length,full=(1<<n)-1;int[] order=new int[n],can=new int[n],image=new int[n];
     for(int i=0;i<n;i++){
        order[i]=i;
        for(int j=0;j<n;j++)if(tag[i]==h.tag[j])can[i]|=1<<j;
        if(can[i]==0)return 0;
        for(int j=i;j>0&&pc(can[order[j]])<pc(can[order[j-1]]);j--){int z=order[j];order[j]=order[j-1];order[j-1]=z;}
     }
     long Visit(int t,int unused){
        if(unused==0)return 1;
        int a=order[t],v=can[a]&unused;long ans=0;
        for(int j=0;j<t&&v!=0;j++){
           int b=order[j],s=image[j];
           v&=(g[b]&(1<<a))!=0?h.g[s]:~h.g[s];
           if(f!=null)v&=(f[b]&(1<<a))!=0?h.f[s]:~h.f[s];
        }
        while(v!=0){
           int x=ix(v);v&=v-1;image[t]=x;int rep=1;
           if(count)for(int r=v;r!=0;r&=r-1){
              int y=ix(r),outside=full^(1<<x)^(1<<y);
              if(((h.g[x]^h.g[y])&outside)==0&&(h.f==null||((h.f[x]^h.f[y])&outside)==0)){
                 v^=1<<y;rep++;
              }
           }
           long w=Visit(t+1,unused^(1<<x));if(!count&&w!=0)return 1;
           ans+=w*rep;
        }return ans;
     }
     return Visit(0,full);
   }
   public long Weight()=>fact(g.Length)/Iso(this,true);
 }
 class Pool {
    Dictionary<ulong,List<Obj>> buckets=new Dictionary<ulong,List<Obj>>();
    public List<Obj> list=new List<Obj>();
    public Obj Intern(Obj a){
      List<Obj> b;
      if(!buckets.TryGetValue(a.key,out b)){b=new List<Obj>();buckets.Add(a.key,b);}
      foreach(var y in b)if(a.Iso(y)!=0)return y;
      b.Add(a);list.Add(a);return a;
    }
 }
 static Pool Ordinary(int n,int s,int N, StringBuilder sb){
   Pool P=new Pool();P.Intern(new Obj(new int[0]));
   // Delete a maximum red degree vertex, an operation preserving avoidance.
   for(int t=0;t<N;t++){
      Pool Q=new Pool();int all=(1<<t)-1;
      foreach(var x in P.list){
        int[] r=x.g,b=Inv(r);int mx=0,top=0;
        for(int j=0;j<t;j++)mx=Math.Max(mx,pc(r[j]));
        for(int j=0;j<t;j++)if(pc(r[j])==mx)top|=1<<j;
        var goodR=Free(r,n);var goodB=Free(b,s);
        for(int a=all;a>=0;a--){
          if(pc(a)<mx||(pc(a)==mx&&(a&top)!=0)||!goodR[a]||!goodB[all^a])continue;
          var w=new int[t+1];Array.Copy(r,w,t);
          for(int c=a;c!=0;c&=c-1)flip(w,t,ix(c));
          Q.Intern(new Obj(w));
        }
      }
      P=Q;sb.AppendLine("order "+(t+1)+" ordinary orbits "+P.list.Count);
   }return P;
 }
 static int edges(int[] g,int V){
    int d=0;for(int a=V;a!=0;a&=a-1)d+=pc(g[ix(a)]&V);return d/2;
 }
 static int adj(int[] g,int V){
    int d=0;for(int a=V;a!=0;a&=a-1)d|=g[ix(a)];return d;
 }
 static bool S(int[] red,int[] blue,int X,int U){
    for(int r=X;r!=0;r&=r-1)if(pc(red[ix(r)]&U)>1)return false;
    if(edges(blue,U)<=1){
       int rem=X;
       while(rem!=0){
          int c=rem&-rem;
          for(;;){int d=c|(adj(red,c)&X);if(c==d)break;c=d;}
          if(pc(adj(red,c)&U)>1)return false;
          rem^=c;
       }
       return true;
    }
    int z=U&~adj(blue,X);
    if(z!=0)return pc(blue[ix(z)]&U)<=1&&edges(blue,U^z)<=1;
    if(pc(U)!=5||pc(X)!=2)return false;
    int A=U&blue[ix(X)]&blue[ix(X&(X-1))];
    return pc(A)==3&&edges(blue,U)==edges(blue,A)&&(edges(red,X)==0||edges(red,A)==0);
 }
 static int Orient(int[] red,int[] blue,int n,int s,int N){
    int all=(1<<N)-1,ways=0;
    // Red is the clique colour in T or the large block colour in S.
    if(s%2==1 && N==2*(n-1)){
       for(int a=1;a<all;a+=2)if(pc(a)==n-1){
          int b=all^a;
          if(edges(blue,a)==0&&edges(blue,b)==0&&edges(red,all)-edges(red,a)-edges(red,b)<=1)ways++;
       }
    }
    if(s%2==0 && s>=6 && n>=s && N==n+s/2-2){
       for(int X=1;X<all;X++)if(pc(X)==s/2-1&&S(red,blue,X,all^X))ways++;
    }
    return ways;
 }
 static int Classify(Obj z,int n,int s,int N){
    if(n==s&&n<=4)return z.f.Sum(pc)==0?1:0;
    if(s==4&&n>=6)return z.g.Count(x=>pc(x)<=1);
    var b=Inv(z.g);for(int i=0;i<N;i++)b[i]|=z.f[i];
    return Orient(z.g,b,n,s,N)+Orient(b,z.g,s,n,N);
 }
 public static string Run(int n,int s,int N){
   if(N>14 || n<s || s<3)throw new ArgumentException();
   var sb=new StringBuilder();sb.AppendLine($"n={n} s={s} N={N}");
   Pool P=Ordinary(n,s,N,sb),shapes=new Pool(),colors=new Pool();
   var tally=new long[100];var orbits=new int[100];int all=(1<<N)-1;
   foreach(var x in P.list){
     var g=x.g;var blue=Inv(g);var wild=new int[N];
     var alpha=Alpha(Free(g,n));long weight=x.Weight();
     // Add blue to old red edges in strictly increasing edge order.
     void Go(int start,int j){
        int d=0;var ok=Free(blue,s);
        for(int a=0;a<=all;a++)if(ok[a])d=Math.Max(d,pc(a)+alpha[all^a]);
        var f=(int[])wild.Clone();var ob=shapes.Intern(new Obj(f));
        ob.best=Math.Max(ob.best,d);
        var pair=new Obj(g,f);
        if(colors.Intern(pair)==pair)orbits[j]++;
        tally[j]+=weight;
        for(int u=0;u<N;u++)for(int v=u+1;v<N;v++){
           int edge=u*N+v;
           if(edge<start || (g[u]&(1<<v))==0)continue;
           if(Path(blue,u,v,all^(1<<u)^(1<<v),s-1))continue;
           flip(blue,u,v);flip(wild,u,v);Go(edge+1,j+1);flip(blue,u,v);flip(wild,u,v);
        }
     }
     Go(0,0);
   }
   var check=new long[100];foreach(var z in colors.list)check[z.f.Sum(pc)/2]+=z.Weight();
   if(!check.SequenceEqual(tally))throw new Exception("Orbit-stabilizer mismatch");
   // Post-search only. Count distinct oriented partitions, not I/II witnesses.
   var ways=colors.list.GroupBy(z=>Classify(z,n,s,N)).OrderBy(a=>a.Key);
   foreach(var w in ways){
      if(w.Key<1 || (w.Key!=1 && (n!=6||s!=6)))throw new Exception("Structural mismatch");
      sb.AppendLine($"partitions={w.Key} orbits={w.Count()}");
   }
   for(int j=0;j<100;j++)if(orbits[j]>0)sb.AppendLine($"j={j} labelled={tally[j]} orbits={orbits[j]}");
   sb.AppendLine($"total={tally.Sum()} orbits={orbits.Sum()} distinctF={shapes.list.Sum(z=>z.Weight())} shapes={shapes.list.Count}");
   foreach(var group in shapes.list.GroupBy(z=>z.best).OrderBy(a=>a.Key))sb.AppendLine($"D={group.Key} #types={group.Count()} #labelled={group.Sum(z=>z.Weight())}");
   foreach(var z in shapes.list.OrderByDescending(x=>x.best)){
      sb.Append($"F {z.best} {z.Weight()}");
      for(int a=0;a<N;a++)for(int b=0;b<a;b++)if((z.g[a]&(1<<b))!=0)sb.Append($" {b}-{a}");
      sb.AppendLine();
   }
   return sb.ToString();
 }
}
