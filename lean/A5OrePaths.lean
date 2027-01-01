import A5DensityClosure
namespace A5
variable {V : Type} {G : Graph V} {U : List V} {r : V} {L : Nat}

namespace RootPath
theorem closeAtStart (p : RootPath G U r L) (large : 2≤L) (adj : G (p.f L) (p.f 0)) :
    Nonempty (Cycle (OnSet G U) (L+1)) := by
  simpa using p.suffixCycle (e:=0) (by omega) adj

theorem crossClose (p : RootPath G U r L) (s : Simple G) (large : 2≤L) {i : Nat}
    (hi : i<L) (back : G (p.f L) (p.f i)) (front : G (p.f 0) (p.f (i+1))) :
    Nonempty (Cycle (OnSet G U) (L+1)) := by
  let q := p.turnPath s hi (s.2 _ _ back)
  apply q.closeAtStart large
  rw [show q.f L=p.f (i+1) from p.turnEnd s hi _,show q.f 0=p.f 0 from q.first.trans p.first.symm]
  exact s.2 _ _ front

theorem outsideClose (p : RootPath G U r L) (s : Simple G) (large : 1≤L)
    {v : V} (mv : v∈U) (off : ∀i,i≤L → p.f i≠v) (back : G (p.f L) v) (front : G (p.f 0) v) :
    Nonempty (Cycle (OnSet G U) (L+2)) := by
  let q := p.extendPath v mv off back
  apply q.closeAtStart (by omega)
  change G (if L+1≤L then p.f (L+1) else v) (if 0≤L then p.f 0 else v)
  simpa [show ¬L+1≤L by omega] using s.2 _ _ front
end RootPath

/-- Ore's path-to-cycle closure, with the actual longer-cycle alternative.
The path need not be a longest path and the endpoints need not be nonadjacent. -/
theorem oreCycleFromPath (s : Simple G) (nd : U.Nodup) (p : RootPath G U r L)
    (large : 2≤L) (degree : U.length≤degOn G (p.f 0) U+degOn G (p.f L) U) :
    Nonempty (Cycle (OnSet G U) (L+1)) ∨ Nonempty (Cycle (OnSet G U) (L+2)) := by
  classical
  apply Classical.byContradiction;intro no
  let A := U.filter (flagEdge G (p.f 0))
  let B := U.filter (flagEdge G (p.f L))
  let onP (v : V) := ∃i,i≤L ∧ p.f i=v
  let idx (v : V) := if h:onP v then Classical.choose h else 0
  have ix (v : V) (h : onP v) : idx v≤L ∧ p.f (idx v)=v := by simpa [idx,h] using Classical.choose_spec h
  let sh (v : V) := if onP v then p.f (idx v-1) else v
  have adjA {v} (m : v∈A) : G (p.f 0) v := (flagEdge_iff ..).mp (List.mem_filter.mp m).2
  have adjB {v} (m : v∈B) : G (p.f L) v := (flagEdge_iff ..).mp (List.mem_filter.mp m).2
  have nz (v : V) (m : v∈A) (h : onP v) : 0<idx v := by
    have q := (ix v h).2
    by_cases z : idx v=0
    · rw [z] at q;exact (s.1 _ (q▸adjA m)).elim
    · omega
  have uSh (v : V) (m : v∈A) : sh v∈U := by
    by_cases h : onP v
    · simp only [sh,if_pos h];have := (ix v h).1;exact p.inside _ (by omega)
    · simpa [sh,h] using (List.mem_filter.mp m).1
  have inj (a b : V) (ma : a∈A) (mb : b∈A) (eq : sh a=sh b) : a=b := by
    by_cases ha : onP a <;> by_cases hb : onP b
    · have x:=ix a ha;have y:=ix b hb;have := nz a ma ha;have := nz b mb hb
      simp only [sh,if_pos ha,if_pos hb] at eq
      have q := p.unique _ _ (by omega : idx a-1≤L) (by omega : idx b-1≤L) eq
      exact x.2.symm.trans ((congrArg p.f (show idx a=idx b by omega)).trans y.2)
    · have x := ix a ha;simp only [sh,if_pos ha,if_neg hb] at eq
      exact (hb ⟨idx a-1,by omega,eq⟩).elim
    · have y := ix b hb;simp only [sh,if_neg ha,if_pos hb] at eq
      exact (ha ⟨idx b-1,by omega,eq.symm⟩).elim
    · simpa [sh,ha,hb] using eq
  have dis (v : V) (ma : v∈A) (mb : sh v∈B) : False := by
    by_cases h : onP v
    · have x:=ix v h;have lo:=nz v ma h
      have back := adjB mb;simp only [sh,if_pos h] at back
      have front := adjA ma
      rw [←x.2] at front
      exact no (.inl (p.crossClose s large (i:=idx v-1) (by omega) back (by rwa [show idx v-1+1=idx v by omega])))
    · have back:=adjB mb;simp only [sh,if_neg h] at back
      exact no (.inr (p.outsideClose s (by omega) (List.mem_filter.mp ma).1 (fun i hi eq => h ⟨i,hi,eq⟩) back (adjA ma)))
  have notEnd (v : V) (ma : v∈A) : sh v≠p.f L := by
    intro eq;by_cases h : onP v
    · have x:=ix v h;have y:=nz v ma h;simp only [sh,if_pos h] at eq
      have := p.unique _ _ (by omega : idx v-1≤L) (by omega : L≤L) eq;omega
    · simp only [sh,if_neg h] at eq;exact h ⟨L,by omega,eq.symm⟩
  have na : A.Nodup := nd.filter _
  have ni : (A.map sh).Nodup := List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun ma mb ne eq => ne (inj _ _ ma mb eq)) na)
  have nab : ((A.map sh)++B).Nodup := List.pairwise_append.mpr ⟨ni,nd.filter _,by
    intro a ma b mb eq;subst b;obtain ⟨v,mv,rfl⟩:=List.mem_map.mp ma;exact dis _ mv mb⟩
  have ne : p.f L∉(A.map sh)++B := by
    intro m;rcases List.mem_append.mp m with m|m
    · obtain ⟨v,mv,eq⟩:=List.mem_map.mp m;exact notEnd _ mv eq
    · exact s.1 _ (adjB m)
  have nu := List.nodup_cons.mpr ⟨ne,nab⟩
  have sub : p.f L::((A.map sh)++B) ⊆ U := by
    intro v m;rcases List.mem_cons.mp m with eq|m
    · exact eq.symm▸p.inside L (by omega)
    · rcases List.mem_append.mp m with m|m
      · obtain ⟨v,mv,rfl⟩:=List.mem_map.mp m;exact uSh _ mv
      · exact (List.mem_filter.mp m).1
  have w:=size_le nu sub
  change U.length≤A.length+B.length at degree
  simp only [List.length_cons,List.length_append,List.length_map] at w
  omega
#print axioms oreCycleFromPath
end A5
