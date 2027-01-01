import A5TriangleDegree
namespace A5
variable {V :Type} [DecidableEq V] {G:Graph V}
theorem productFourLe (a b:Nat) : 4*(a*b)≤(a+b)*(a+b) :=by
  have h (x y:Nat) (le:x≤y) : 4*(x*y)≤(x+y)*(x+y):=by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le le
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm j x];omega
  rcases Nat.le_total a b with z|z;exact h a b z
  simpa [Nat.mul_comm b a,Nat.add_comm b a] using h b a z

theorem nonBipTwo (sg:Simple G) {U:List V} (non:¬BipartiteOn (OnSet G U)) : 2≤U.length :=by
  classical
  have e : ∃x y,OnSet G U x y:=by
    apply Classical.byContradiction;intro nope;exact non ⟨fun _=>false,fun i j h=>False.elim (nope ⟨i,j,h⟩)⟩
  obtain ⟨i,j,mi,mj,edge⟩:=e
  have ne:i≠j:=fun h=>sg.1 j (h ▸ edge)
  exact size_le (u:=[i,j]) (by simp [ne]) (by intro t mt;simp at mt;rcases mt with rfl|rfl <;> assumption)

theorem bipRemTriangleBound (sg:Simple G) {U:List V} (nu:U.Nodup) {u:V} (mu:u∈U)
    (non:¬BipartiteOn (OnSet G U)) (no:NoTriangleOn G U) (bip:BipartiteOn (OnSet G (U.erase u))) :
    4*edgeCount G U≤(U.length-1)*(U.length-1)+4 :=by
  obtain ⟨f,col⟩:=bip
  let W:=U.erase u
  let A:=W.filter f
  let B:=W.filter (fun t=> !(f t))
  have am (t:V) : t∈A ↔ t∈W ∧ f t=true:=by simp [A]
  have bm (t:V) : t∈B ↔ t∈W ∧ f t=false:=by simp [B]
  have sa (i:V) (mi:i∈A) : i∈U:=List.mem_of_mem_erase ((am _).mp mi).1
  have sb (i:V) (mi:i∈B) : i∈U:=List.mem_of_mem_erase ((bm _).mp mi).1
  have ia : IndependentOn G A:=fun i mi j mj e=>col i j ⟨((am _).mp mi).1,((am _).mp mj).1,e⟩ (((am _).mp mi).2.trans ((am _).mp mj).2.symm)
  have ib : IndependentOn G B:=fun i mi j mj e=>col i j ⟨((bm _).mp mi).1,((bm _).mp mj).1,e⟩ (((bm _).mp mi).2.trans ((bm _).mp mj).2.symm)
  obtain ⟨a,ma,av,ua⟩:=neighborsEachColour sg nu non f col true
  obtain ⟨b,mb,bv,ub⟩:=neighborsEachColour sg nu non f col false
  have bd:=deficitFromTriangleFree ((nu.erase u).filter f) ((nu.erase u).filter (fun t=> !(f t)))
    (fun {_} m=>sa _ m) (fun {_} m=>sb _ m) mu ((am a).mpr ⟨ma,av⟩) ((bm b).mpr ⟨mb,bv⟩) ua ub no
  change degOn G u A+degOn G u B≤missed G A B+1 at bd
  have perm:(A++B).Perm W:=List.filter_append_perm _ _
  have e:=edgesPerm G sg (List.perm_cons_erase mu)
  change edgeCount G U=degOn G u W+edgeCount G W at e
  rw [←edgesPerm G sg perm,←degPerm G u perm,degreeAppend] at e
  have total:=bipEdgesPlusMissing ia ib
  have prod:=productFourLe A.length B.length
  have eq:=perm.length_eq;simp only [List.length_append] at eq
  have z:W.length=U.length-1:=List.length_erase_of_mem mu
  rw [←z,←eq];omega

/-- Brandt 1997 Lemma 2 (independent proof): the sharp nonbipartite
triangle-free edge bound, without Hamiltonicity or external lemmas. -/
theorem brandtTriangle (sg:Simple G) {U:List V} (nu:U.Nodup)
    (non:¬BipartiteOn (OnSet G U)) (dense:(U.length-1)*(U.length-1)+4<4*edgeCount G U) :
    Nonempty (Cycle (OnSet G U) 3) :=by
  generalize hn:U.length=n
  induction n using Nat.strongRecOn generalizing U with
  | ind n ih =>
    apply Classical.byContradiction;intro none
    have no:=noTriangleOfNoCycle sg none
    obtain ⟨u,mu,low⟩:=triangleFreeLow nu no non
    have de:=denseAfterLowDeletion sg mu (nonBipTwo sg non) low dense
    by_cases bip:BipartiteOn (OnSet G (U.erase u))
    · exact Nat.not_le_of_gt dense (bipRemTriangleBound sg nu mu non no bip)
    · have le:=List.length_erase_of_mem mu
      have pos:=List.length_pos_of_mem mu
      obtain ⟨c⟩:=ih (U.erase u).length (by omega) (nu.erase u) bip de rfl
      exact none (weakenCycle c (fun _ _ e=>⟨List.mem_of_mem_erase e.1,List.mem_of_mem_erase e.2.1,e.2.2⟩))
#print axioms brandtTriangle
end A5


