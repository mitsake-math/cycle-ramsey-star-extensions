import A5OrdinaryOrder
namespace A5
set_option grind.warning false
variable {V:Type} [DecidableEq V] {F:Graph V}
structure MatchingSlots (F:Graph V) (p:Nat) where
  left : Fin p→V
  right : Fin p→V
  linj : ∀i j,left i=left j → i=j
  rinj : ∀i j,right i=right j → i=j
  dis : ∀i j,left i≠right j
  edge : ∀i,F (left i) (right i)

theorem matchingQuotient (H:Host V) {p:Nat} (M:MatchingSlots F p) :
    ∃(Q:V→V)(T:List V),T.Nodup ∧ T.length+p=H.all.length ∧ (∀x,Q x∈T) ∧
      (∀f,Invariant F f → ∀x,f (Q x)=f x) ∧
      ∀x y,x≠y → Q x=Q y → ∃i,Pair (M.left i) (M.right i) x y :=by
  classical
  let B:=(List.finRange p).map M.right
  have nb:B.Nodup:=mapDistinct M.rinj (finiteHost p).nd
  have mem (t:V):t∈B ↔ ∃i,M.right i=t:=by simp [B,List.finRange,List.mem_ofFn]
  obtain ⟨T,nt,lt,cover⟩:=outside H nb
  let Q (t:V):=if h:∃i,M.right i=t then M.left (Classical.choose h) else t
  have fix (t:V) (n:¬∃i,M.right i=t):Q t=t:=by simp [Q,n]
  have right (i:Fin p):Q (M.right i)=M.left i:=by
    have h:∃j,M.right j=M.right i:=⟨i,rfl⟩
    simp only [Q,dif_pos h];rw [M.rinj _ _ (Classical.choose_spec h)]
  have tr (x:V): Q x∈T:=by
    apply (cover _).mpr;intro m;obtain ⟨j,ej⟩:=(mem _).mp m
    by_cases h:∃i,M.right i=x
    · obtain ⟨i,rfl⟩:=h;rw [right] at ej;exact M.dis _ _ ej.symm
    · exact h ⟨j,(fix _ h) ▸ ej⟩
  refine ⟨Q,T,nt,by simpa [B] using lt,tr,?_,?_⟩
  · intro f inv x;by_cases h:∃i,M.right i=x
    · obtain ⟨i,rfl⟩:=h;rw [right];exact inv _ _ (M.edge i)
    · rw [fix _ h]
  · intro x y ne e;by_cases hx:∃i,M.right i=x
    · obtain ⟨i,rfl⟩:=hx;rw [right] at e
      by_cases hy:∃j,M.right j=y
      · obtain ⟨j,rfl⟩:=hy;rw [right] at e;exact False.elim (ne (congrArg M.right (M.linj _ _ e)))
      · rw [fix _ hy] at e;exact ⟨i,.inr ⟨rfl,e.symm⟩⟩
    · rw [fix _ hx] at e;by_cases hy:∃j,M.right j=y
      · obtain ⟨j,rfl⟩:=hy;rw [right] at e;exact ⟨j,.inl ⟨e,rfl⟩⟩
      · rw [fix _ hy] at e;exact False.elim (ne e)

theorem matchingWidth (H:Host V) (sf:Simple F) {q p:Nat} (M:MatchingSlots F p) (w:Wide F q) :
    q+p≤H.all.length ∧ (q+p=H.all.length → ∀x y,F x y ↔ ∃i,Pair (M.left i) (M.right i) x y) :=by
  obtain ⟨Q,T,nt,lt,into,compat,classes⟩:=matchingQuotient H M
  obtain ⟨f,U,inv,nu,sep,qq⟩:=w
  have ff:=compat f inv
  have inj (x:V) (mx:x∈U) (y:V) (my:y∈U) (eq:Q x=Q y):x=y:=sep _ mx _ my ((ff x).symm.trans ((congrArg f eq).trans (ff y)))
  have len:=injection nu Q inj (fun x _=>into x)
  refine ⟨by omega,?_⟩;intro eq
  have nd:(U.map Q).Nodup:=List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun mx my ne e=>ne (inj _ mx _ my e)) nu)
  have cover:=fullBySize nd nt (fun x m=>by obtain ⟨t,_,rfl⟩:=List.mem_map.mp m;exact into t) (by simp;omega)
  have rep (x:V):∃t,t∈U ∧ Q t=Q x:=List.mem_map.mp (cover _ (into x))
  intro x y;constructor
  · intro edge;have ne:x≠y:=fun h=>sf.1 _ (h ▸ edge)
    obtain ⟨a,ma,ea⟩:=rep x;obtain ⟨b,mb,eb⟩:=rep y
    have xy:=inv _ _ edge
    have ab:f a=f b:=calc
      f a=f (Q a):=(ff a).symm
      _=f (Q x):=congrArg f ea
      _=f x:=ff x
      _=f y:=xy
      _=f (Q y):=(ff y).symm
      _=f (Q b):=congrArg f eb.symm
      _=f b:=ff b
    exact classes _ _ ne (ea.symm.trans ((congrArg Q (sep _ ma _ mb ab)).trans eb))
  · rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩;exact M.edge i;exact sf.2 _ _ (M.edge i)

/-- In the rank criterion region, a feasible prescription has matching
size at most k; if k is attained, the graph is that matching plus isolates. -/
theorem matchingRigidity (H:Host V) (sf:Simple F) {n k p:Nat} (hk:3≤k) (hn:2*k≤n)
    (order:H.all.length=n-1+(k-1)) (rank:RankTest F (n-2)) (M:MatchingSlots F p) :
    p≤k ∧ (p=k → ∀x y,F x y ↔ ∃i,Pair (M.left i) (M.right i) x y) :=by
  have w:Wide F (n-2):=by
    rcases rank with h|h
    · obtain ⟨f,u,iv,nd,sep,len⟩:=h;exact ⟨f,u,iv,nd,sep,by omega⟩
    · exact h.1
  have b:=matchingWidth H sf M w
  exact ⟨by omega,fun eq=>b.2 (by omega)⟩
#print axioms matchingRigidity
end A5


