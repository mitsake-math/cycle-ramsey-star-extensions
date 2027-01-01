import A5EndpointCost
namespace A5
variable {V : Type}

theorem emptyEdgeCount {G : Graph V} {U : List V} (em : ∀a,a∈U → ∀b,b∈U → ¬G a b) :
    edgeCount G U=0 := by
  induction U with
  | nil => rfl
  | cons a l ih =>
    have no : l.filter (flagEdge G a)=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro x mx;simpa [flagEdge] using em a (by simp) x (by simp [mx])
    have rest := ih (fun t mt v mv => em t (by simp [mt]) v (by simp [mv]))
    simp [edgeCount,no,rest]

theorem edgeBoundNoLong (G : Graph V) (s : Simple G) (d : Nat) (hd : 3≤d) (U : List V)
    (nu : U.Nodup) (ban : ∀m,d≤m → ¬Nonempty (Cycle (OnSet G U) m)) :
    2*edgeCount G U≤(U.length-1)*(d-1) := by
  classical
  generalize zn : U.length=z
  induction z using Nat.strongRecOn generalizing U with
  | ind z ih =>
    by_cases edge : ∃a,a∈U ∧ ∃b,b∈U ∧ G a b
    · obtain ⟨r,mr,b,mb,rb⟩ := edge
      have start : Nonempty (RootPath G U r 1) := ⟨RootPath.single s mr mb rb⟩
      obtain ⟨L,_,⟨p⟩,mx⟩ := maxNatWitness (P:=fun l => Nonempty (RootPath G U r l))
        (m:=z) ⟨1,by have h:=(Classical.choice start).lengthBound;omega,start⟩
      have maxlen (j : Nat) (h : Nonempty (RootPath G U r j)) : j≤L := mx j
        (by have w:=(Classical.choice h).lengthBound;omega) h
      have pos := maxlen 1 start
      let ep (v : V) := ∃q : RootPath G U r L,q.f L=v
      let a (v : V) : Bool := decide (ep v)
      let E := U.filter a
      let C := U.filter (fun v => !(a v))
      have perm : (E++C).Perm U := List.filter_append_perm _ _
      have inE (v : V) (hv : ep v) : v∈E := by
        obtain ⟨q,eq⟩:=hv
        exact List.mem_filter.mpr ⟨eq▸q.inside L (by omega),by simpa [a] using (show ep v from ⟨q,eq⟩)⟩
      have nonE : E≠[] := fun hn => by have m:=inE _ ⟨p,rfl⟩;rw [hn] at m;exact List.not_mem_nil m
      have cu : C⊆U := fun _ m => (List.mem_filter.mp m).1
      have out (v : V) (mc : v∈C) : v∉E := by
        intro me;have ha: a v=true := (List.mem_filter.mp me).2
        have hb : (!(a v))=true := (List.mem_filter.mp mc).2
        simp [ha] at hb
      have cr : r∈C := by
        have no : ¬ep r := by
          rintro ⟨q,eq⟩;have z0:=q.unique L 0 (by omega) (by omega) (eq.trans q.first.symm);omega
        exact List.mem_filter.mpr ⟨mr,by simp [a,no]⟩
      have nc : C.Nodup := nu.filter _
      have len := perm.length_eq
      simp only [List.length_append] at len
      have cpos : 0<C.length := List.length_pos_iff.mpr (fun n => by rw [n] at cr;exact List.not_mem_nil cr)
      have epos : 0<E.length := List.length_pos_iff.mpr nonE
      have cap (t : V) (m : t∈E) : degOn G t U+degOn G t C≤d-1 := by
        have is : ep t := by simpa [a] using (List.mem_filter.mp m).2
        obtain ⟨q,rfl⟩:=is
        exact endpointCost s nu q pos maxlen hd ban inE out cu nc
      have rest := ih C.length (by omega) C nc (fun l hl h => by
        obtain ⟨c⟩:=h;exact ban l hl (weakenCycle c (fun _ _ h => ⟨cu h.1,cu h.2.1,h.2.2⟩))) rfl
      have cost:=sumConstantLe E _ (d-1) cap
      have exactcost:=batchCost G s perm
      have eqn : (C.length-1)*(d-1)+E.length*(d-1)=(z-1)*(d-1) := by
        rw [←Nat.add_mul,show C.length-1+E.length=z-1 by omega]
      omega
    · have no := emptyEdgeCount (G:=G) (U:=U) (fun a ma b mb h => edge ⟨a,ma,b,mb,h⟩)
      rw [no];omega

/-- Classical circumference inequality: formally derived for every finite induced list. -/
theorem erdosGallaiProved (V : Type) : EGInput V := by
  intro G U s nu d hd large
  apply Classical.byContradiction;intro ban
  have h := edgeBoundNoLong G s d hd U nu (fun m hm w => ban ⟨m,hm,w⟩)
  omega

#print axioms erdosGallaiProved
end A5

