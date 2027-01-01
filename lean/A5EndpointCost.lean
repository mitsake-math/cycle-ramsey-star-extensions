import A5PathSuffix
namespace A5
variable {V : Type} {G : Graph V} {U : List V} {r : V} {L d : Nat}

theorem endpointCost (s : Simple G) (nd : U.Nodup) (p : RootPath G U r L)
    (pos : 1≤L) (maxlen : ∀j,Nonempty (RootPath G U r j) → j≤L)
    (big : 3≤d) (ban : ∀m,d≤m → ¬Nonempty (Cycle (OnSet G U) m))
    {E C : List V}
    (inEnd : ∀v, (∃ q : RootPath G U r L,q.f L=v) → v∈E)
    (outEnd : ∀v,v∈C → v∉E) (cu : C ⊆ U) (nc : C.Nodup) :
    degOn G (p.f L) U + degOn G (p.f L) C ≤ d-1 := by
  classical
  let v := p.f L
  let A := U.filter (flagEdge G v)
  let B := C.filter (flagEdge G v)
  have adjA {t} (mt : t∈A) : G v t := by simpa [flagEdge] using (List.mem_filter.mp mt).2
  have loc (t : V) (m : t∈A) : ∃i,i<L ∧ p.f i=t :=
    p.locatesNeighbor s maxlen (List.mem_filter.mp m).1 (adjA m)
  let ix (t : V) := if m : t∈A then Classical.choose (loc t m) else 0
  have ixSpec (t : V) (mt : t∈A) : ix t<L ∧ p.f (ix t)=t := by
    simpa [ix,mt] using Classical.choose_spec (loc t mt)
  have e0 : G v (p.f (L-1)) := by
    have h := s.2 _ _ (p.edges (L-1) (by omega))
    rwa [show L-1+1=L by omega] at h
  obtain ⟨e,⟨he,ve⟩,least⟩ := minNatWitness (P:=fun i => i<L ∧ G v (p.f i)) ⟨L-1,by omega,e0⟩
  have len : L-e+1≤d-1 := by
    by_cases h : e+2≤L
    · have z := p.suffixCycle h ve
      have n : ¬ d≤L-e+1 := fun hd => ban _ hd z
      omega
    · omega
  let Q := (List.range' e (L-e+1)).map p.f
  have qMem {i} (lo : e≤i) (hi : i≤L) : p.f i∈Q := by
    apply List.mem_map.mpr;exact ⟨i,List.mem_range'_1.mpr ⟨lo,by omega⟩,rfl⟩
  let go (t : V) := p.f (ix t+1)
  have low (t : V) (mt : t∈A) : e≤ix t :=
    least _ ⟨(ixSpec t mt).1,(ixSpec t mt).2.symm▸adjA mt⟩
  have imE (t : V) (mt : t∈A) : go t∈E := by
    let h := ixSpec t mt
    have an : G (p.f (ix t)) v := h.2.symm▸s.2 _ _ (adjA mt)
    exact inEnd _ ⟨p.turnPath s h.1 an,p.turnEnd s h.1 an⟩
  have ba (t : V) (m : t∈B) : t∈A := List.mem_filter.mpr
    ⟨cu (List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩
  have inj (x y : V) (mx : x∈A) (my : y∈A) (eq : go x=go y) : x=y := by
    have hx := ixSpec x mx;have hy := ixSpec y my
    have f := p.unique _ _ (by omega : ix x+1≤L) (by omega : ix y+1≤L) eq
    have z : ix x=ix y := by omega
    exact hx.2.symm.trans ((congrArg p.f z).trans hy.2)
  have na : A.Nodup := nd.filter _
  have ni : (A.map go).Nodup := List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun mx my ne eq => ne (inj _ _ mx my eq)) na)
  have both : ((A.map go)++B).Nodup := List.pairwise_append.mpr ⟨ni,nc.filter _,by
    intro x mx y my eq;subst y
    obtain ⟨t,mt,rfl⟩:=List.mem_map.mp mx
    exact outEnd _ (List.mem_filter.mp my).1 (imE t mt)⟩
  have sub : (A.map go)++B ⊆ Q := by
    intro x mx;rcases List.mem_append.mp mx with m|m
    · obtain ⟨t,mt,rfl⟩:=List.mem_map.mp m;have h:=ixSpec t mt;have h':=low t mt
      exact qMem (by omega) (by omega)
    · have ma:=ba x m;have z:=ixSpec x ma
      rw [←z.2];exact qMem (low x ma) (by omega)
  have bound := size_le both sub
  change A.length+B.length≤d-1
  simp only [List.length_append,List.length_map,Q,List.length_range'] at bound
  omega
#print axioms endpointCost
end A5
