import A5DenseDetour
namespace A5
set_option grind.warning false
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V}

theorem neighborsEachColour (sg:Simple G) {U:List V} (nu:U.Nodup) {u:V}
    (non:¬BipartiteOn (OnSet G U)) (f:V→Bool)
    (color:∀i j,OnSet G (U.erase u) i j → f i≠f j) (v:Bool) :
    ∃i,i∈U.erase u ∧ f i=v ∧ G u i := by
  apply Classical.byContradiction;intro no
  apply non
  refine ⟨fun t=>if t=u then v else f t,?_⟩
  intro i j e
  by_cases iu:i=u
  · subst i
    have ju : j≠u:=fun h=>sg.1 u (h ▸ e.2.2)
    have mj:=nu.mem_erase_iff.mpr ⟨ju,e.2.1⟩
    simp [ju];intro q;exact no ⟨j,mj,q.symm,e.2.2⟩
  by_cases ju:j=u
  · subst j
    have mi:=nu.mem_erase_iff.mpr ⟨iu,e.1⟩
    simp [iu];intro q;exact no ⟨i,mi,q,sg.2 _ _ e.2.2⟩
  simp [iu,ju];exact color _ _ ⟨nu.mem_erase_iff.mpr ⟨iu,e.1⟩,nu.mem_erase_iff.mpr ⟨ju,e.2.1⟩,e.2.2⟩

theorem bipMarkedCycleBound {W:List V} {L:Nat} (c:Cycle (OnSet G W) L) (f:V→Bool)
    (color:∀i j,OnSet G W i j → f i≠f j) (v:Bool) (any:V) :
    L≤2*(W.filter (fun t=>decide (f t=v))).length :=by
  have even:=evenCycle c f (fun i mi=>color _ _ (c.edge i mi))
  have h:=blueBound c (W.filter (fun t=>decide (f t=v))) any any (by
    intro i mi;obtain ⟨iw,jw,e⟩:=c.edge i mi
    have ne:=color _ _ ⟨iw,jw,e⟩
    by_cases eq:f i=v
    · exact .inl (by simp [iw,eq])
    · have jj : f (c.next i)=v:=by
        cases v <;> cases h:f i <;> cases q:f (c.next i) <;> simp [h,q] at *
      exact .inr (.inl (by simp [jw,jj])))
  omega

theorem bipDeletionImpossible (sg:Simple G) {U:List V} (nu:U.Nodup) {u:V} (mu:u∈U) {L:Nat}
    (c:Cycle (OnSet G (U.erase u)) L) (maxi:MaxCycleAt (OnSet G U) L) (non:¬BipartiteOn (OnSet G U))
    (dense:((U.erase u).length-1)*((U.erase u).length-1)+4<4*edgeCount G (U.erase u)) :
    ¬BipartiteOn (OnSet G (U.erase u)) :=by
  rintro ⟨f,color⟩
  let W:=U.erase u
  let S (v:Bool):=W.filter (fun t=>decide (f t=v))
  have split (v:Bool) : ((S v)++(S (!v))).Perm W:=by
    have p:=List.filter_append_perm (fun t=>decide (f t=v)) W
    have eq:(fun t=> !decide (f t=v))=(fun t=>decide (f t=(!v))) :=by
      funext t;cases v <;> cases f t <;> rfl
    simpa only [S,←eq] using p
  have aux (v:Bool) (sm:(S (!v)).length≤(S v).length) : False:=by
    have p:=split v
    have n (v:Bool) : (S v).Nodup:=(nu.erase u).filter _
    have id (v:Bool) : IndependentOn G (S v):=by
      intro i mi j mj e
      obtain ⟨iw,iv⟩:=List.mem_filter.mp mi;obtain ⟨jw,jv⟩:=List.mem_filter.mp mj
      exact color _ _ ⟨iw,jw,e⟩ ((of_decide_eq_true iv).trans (of_decide_eq_true jv).symm)
    have dis (t:V) (m:t∈S v) (q:t∈S (!v)) : False:=by
      have p:=of_decide_eq_true (List.mem_filter.mp m).2
      have r:=of_decide_eq_true (List.mem_filter.mp q).2
      cases v <;> simp_all
    obtain ⟨a,ma,av,ua⟩:=neighborsEachColour sg nu non f color v
    obtain ⟨b,mb,bv,ub⟩:=neighborsEachColour sg nu non f color (!v)
    have eq:=p.length_eq;simp only [List.length_append] at eq
    have ee:=edgesPerm G sg p
    have det:=detourAcrossBip sg (n v) (n (!v)) dis (id v) (id (!v))
      (fun _ h=>List.mem_of_mem_erase (p.mem_iff.mp h)) mu (fun h=>nu.not_mem_erase (p.mem_iff.mp h))
      (show a∈S v by simp [S,W,ma,av]) (show b∈S (!v) by simp [S,W,mb,bv]) ua ub sm (by rw [eq,ee];exact dense)
    have bound:=bipMarkedCycleBound c f color (!v) u
    change L≤2*(S (!v)).length at bound
    exact maxi _ (by omega) det
  by_cases h:(S false).length≤(S true).length
  · exact aux true h
  · exact aux false (by change (S true).length≤(S false).length;omega)
#print axioms bipDeletionImpossible
end A5


