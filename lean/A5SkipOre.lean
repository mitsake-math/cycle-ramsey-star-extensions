import A5Penultimate
namespace A5
set_option grind.warning false
variable {V:Type} [DecidableEq V]
theorem skipOreClose {G:Graph V} (sg:Simple G) {n:Nat} (c:Cycle G n) (big:4≤n)
    (a:V) (ma:a∈c.s)
    (heavy:n+1≤degOn G a c.s+degOn G (iterateStep c.next a (n-2)) c.s) : Nonempty (Cycle G (n-1)):=by
  classical
  let f:=iterateStep c.next a
  obtain ⟨_ret,nd,onto⟩:=cycleTrace c ma
  let W:=(List.range (n-1)).map f
  have llen:W.length=n-1:=by simp [W]
  have ne : n=n-1+1:=by omega
  have all : ((List.range n).map f).Perm c.s:=permSameLength nd (fun v m=>(onto v).mpr m) (by simp [c.len])
  have spl : (List.range n).map f=W++[f (n-1)]:=by
    calc
      _=(List.range ((n-1)+1)).map f:=congrArg (fun m=>(List.range m).map f) ne
      _=_:=by rw [List.range_succ,List.map_append];rfl
  have pw:(W++[f (n-1)]).Perm c.s:=spl ▸ all
  have nw:W.Nodup:=List.pairwise_append.mp (pw.nodup_iff.mpr c.nd) |>.1
  have deg (v:V):degOn G v c.s≤degOn G v W+1:=by
    rw [←degPerm G v pw,degreeAppend,degCons];change _+(if _ then 1 else 0)+0≤_+1
    split <;> omega
  let p:RootPath G W a (n-2):=⟨f,rfl,fun i j bi bj e=>injectionRange nd (by omega) (by omega) e,
    fun i bi=>List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,fun i _=>c.edge _ (traceInside c ma i)⟩
  have h1:=deg a;have h2:=deg (f (n-2))
  have h:W.length≤degOn G (p.f 0) W+degOn G (p.f (n-2)) W:=by
    change W.length≤degOn G a W+degOn G (f (n-2)) W
    change n+1≤degOn G a c.s+degOn G (f (n-2)) c.s at heavy;omega
  rcases oreCycleFromPath sg nw p (by omega) h with h|h
  · obtain ⟨q⟩:=h;exact (show n-2+1=n-1 by omega) ▸ weakenCycle q (fun _ _ e=>e.2.2)
  · obtain ⟨q⟩:=h;have cap:=size_le q.nd (w:=W) (fun t m=>(q.edge _ m).1);rw [q.len,llen] at cap;omega
#print axioms skipOreClose
end A5

