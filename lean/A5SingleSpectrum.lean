import A5CertifiedConsequences
namespace A5.SingleCount
open ColourWords
variable {V:Type} [DecidableEq V]
def graph (p:V×V):Graph V:=Pair p.1 p.2
def graphs (l:List V):List (Graph V):=(fun _ _=>False)::(edges l).map graph
omit [DecidableEq V] in
theorem graphAt (e:V×V):graph e e.1 e.2:=.inl ⟨rfl,rfl⟩
omit [DecidableEq V] in
theorem pairGraphSimple {e:V×V}(h:e.1≠e.2):Simple (graph e):=by
  constructor
  · intro x hh;rcases hh with ⟨u,v⟩|⟨v,u⟩ <;> exact h (u.symm.trans v)
  · intro x y h;rcases h with ⟨u,v⟩|⟨v,u⟩;exact .inr ⟨v,u⟩;exact .inl ⟨u,v⟩
omit [DecidableEq V] in
theorem graphsND {l:List V}(nd:l.Nodup):(graphs l).Nodup:=by
  apply List.nodup_cons.mpr;constructor
  · intro h;obtain ⟨e,_,eq⟩:=List.mem_map.mp h
    have pos:=graphAt e;rw [eq] at pos;exact pos
  · apply List.pairwise_map.mpr;apply (keys nd).imp
    intro e d ne eq
    have m:=graphAt e;rw [eq] at m
    exact ne m
omit [DecidableEq V] in
theorem graphCount (l:List V):(graphs l).length=1+pairsN l.length:=by simp [graphs,edgeLength,Nat.add_comm]
omit [DecidableEq V] in
theorem enumerates (H:Host V)(pos:0<H.all.length)(F:Graph V):
    F∈graphs H.all ↔ Simple F ∧ Single F:=by
  classical
  obtain ⟨x,_⟩:=List.exists_mem_of_length_pos pos
  constructor
  · intro h;rcases List.mem_cons.mp h with rfl|h
    · exact ⟨emptySimple,⟨x,x,fun _ _ e=>e.elim⟩⟩
    · obtain ⟨e,m,rfl⟩:=List.mem_map.mp h
      exact ⟨pairGraphSimple (keyNe H.nd m),⟨e.1,e.2,fun _ _ z=>z⟩⟩
  · rintro ⟨sf,a,b,key⟩
    by_cases any:∃q z,F q z
    · obtain ⟨i,j,on⟩:=any
      have diff:i≠j:=fun h=>sf.1 _ (h ▸ on)
      obtain ⟨e,mem,hit⟩:=keyCovers (H.full i) (H.full j) diff
      have swap:∀u v,Pair i j u v ↔ F u v:=by
        intro u v;constructor
        · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩);exact on;exact sf.2 _ _ on
        · intro m
          rcases key i j on with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact key _ _ m
          · rcases key _ _ m with h|h;exact .inr h;exact .inl h
      have eq:graph e=F:=by
        funext u v;apply propext
        rcases hit with ⟨u0,v0⟩|⟨v0,u0⟩
        · change Pair e.1 e.2 u v ↔ _;rw [←u0,←v0];exact swap u v
        · change Pair e.1 e.2 u v ↔ _;rw [←u0,←v0,←swap u v];unfold Pair;exact or_comm
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,mem,eq⟩)
    · have eq:F=(fun _ _=>False):=by funext q z;apply propext;exact ⟨fun e=>any ⟨q,z,e⟩,False.elim⟩
      exact List.mem_cons.mpr (.inl eq)
omit [DecidableEq V] in
theorem maxUnique {F:Graph V}{n s d e:Nat}(a:Maximum F n s d)(b:Maximum F n s e):d=e:=
  Nat.le_antisymm (b.2 _ a.1) (a.2 _ b.1)
theorem balancedSpectrum (H:Host V){k n:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (odd:n%2=1)(sm:n<3*k):
    (graphs H.all).Nodup ∧ (graphs H.all).length=1+pairsN H.all.length ∧
    ∀F:Graph V,F∈graphs H.all ↔ Simple F ∧ Feasible F n k ∧ Maximum F n (2*k) (2*k):=by
  have pos:0<H.all.length:=by rw [ord];unfold CriticalSize;split <;> omega
  refine ⟨graphsND H.nd,graphCount _,?_⟩;intro F
  rw [enumerates H pos];constructor
  · rintro ⟨s,f⟩;have h:=(HFS.mainUnconditional H s hk hn ord).1 ⟨odd,sm⟩;exact ⟨s,h.1.mpr f,h.2 f⟩
  · rintro ⟨s,f,_⟩;have h:=(HFS.mainUnconditional H s hk hn ord).1 ⟨odd,sm⟩;exact ⟨s,h.1.mp f⟩
theorem oddEqualityBin (H:Host V){k n:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (odd:n%2=1)(eq:n=3*k):
    ∀F:Graph V,F∈graphs H.all ↔ Simple F ∧ Feasible F n k ∧ Maximum F n (2*k) (2*k):=by
  have pos:0<H.all.length:=by rw [ord];unfold CriticalSize;split <;> omega
  intro F;rw [enumerates H pos];constructor
  · rintro ⟨s,f⟩;have h:=(HFS.mainUnconditional H s hk hn ord).2 (by omega)
    have z:=h.2.1 ⟨odd,eq,f⟩;obtain ⟨x,_⟩:=List.exists_mem_of_length_pos pos;exact ⟨s,(feasibleIffStar x).mpr ⟨_,z.1⟩,z⟩
  · rintro ⟨s,f,top⟩;refine ⟨s,?_⟩
    apply Classical.byContradiction;intro no
    have h:=(HFS.mainUnconditional H s hk hn ord).2 (by omega)
    have tier:=h.2.2 (fun z=>no z.2.2) (h.1.mp f)
    by_cases tiny:SmallSupport F (n-1)
    · have bad:=maxUnique top (tier.1 tiny);omega
    have rest:=tier.2 tiny
    by_cases low:Wide F (n-1)
    · have bad:=maxUnique top (rest.1 low);omega
    have endt:=rest.2 low
    by_cases ab:TestA F k ∨ TestB F k
    · have bad:=maxUnique top (endt.1 ab);omega
    · have bad:=maxUnique top (endt.2 ab);omega
#print axioms balancedSpectrum
#print axioms oddEqualityBin
end A5.SingleCount
