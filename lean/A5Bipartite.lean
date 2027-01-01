import A5Cliques
import A5Raw
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1400000
variable {V : Type} [DecidableEq V]
def BipartiteOn (G : Graph V) := ∃ f : V → Bool, ∀ x y, G x y → f x ≠ f y

omit [DecidableEq V] in
/-- A bipartition of one colour yields two cliques of the other colour
covering the whole listed host exactly. -/
theorem bipartiteCliques (H : Host V) {R B : Graph V}
    (cover : ∀ i j, i≠j → R i j ∨ B i j) (bi : BipartiteOn R) :
    ∃ u v : List V, u.Nodup ∧ v.Nodup ∧ (∀ t, t∈v ↔ t∉u) ∧
    u.length+v.length=H.all.length ∧ IsCliqueOn B u ∧ IsCliqueOn B v ∧
      (∀ i j, (i∈u ↔ j∈u) → ¬R i j) := by
  obtain ⟨f,edge⟩ := bi
  let u := H.all.filter f; let v := H.all.filter (fun i => !(f i))
  have yes (i : V) : i∈u ↔ f i=true := by simp [u,H.full]
  have no (i : V) : i∈v ↔ f i=false := by simp [v,H.full]
  have same (i j : V) (h : i∈u ↔ j∈u) : ¬R i j := by
    intro e
    apply edge i j e
    rw [yes,yes] at h
    cases fi : f i <;> cases fj : f j <;> simp [fi,fj] at h ⊢
  refine ⟨u,v,H.nd.sublist List.filter_sublist,H.nd.sublist List.filter_sublist,?_,
    cutLength H.all f,?_,?_,same⟩
  · intro t; rw [no,yes]; cases f t <;> decide
  · intro i j mi mj ne; exact (cover _ _ ne).resolve_left (same i j (iff_of_true mi mj))
  · intro i j mi mj ne
    have eq : f i=f j := ((no i).mp mi).trans ((no j).mp mj).symm
    exact (cover _ _ ne).resolve_left (fun e => edge i j e eq)

/-- For odd n, a red-bipartite safe colouring necessarily has the unique
balanced exceptional shape. No graph-theoretic classification is assumed. -/
theorem redBipartiteBalanced (H : Host V) {F R B : Graph V} {k n : Nat}
    (hk : 3≤k) (odd : n%2=1) (order : H.all.length=CriticalSize n k)
    (s : Safe F R B n (2*k)) (bi : BipartiteOn R) : n≤3*k ∧ Nonempty (TShape R B k) := by
  obtain ⟨u,v,nu,nv,mem,len,cu,cv,pure⟩ := bipartiteCliques H s.2.2.1 bi
  have no := s.2.2.2.2.2
  have bu : u.length<2*k := Nat.lt_of_not_ge (fun big => no (cliqueCycle nu cu (by omega) big))
  have bv : v.length<2*k := Nat.lt_of_not_ge (fun big => no (cliqueCycle nv cv (by omega) big))
  simp [CriticalSize,odd] at order
  have lorder := Nat.le_max_left (n-1+(k-1)) (4*k-2)
  have rorder := Nat.le_max_right (n-1+(k-1)) (4*k-2)
  have su : u.length=2*k-1 := by omega
  have sv : v.length=2*k-1 := by omega
  have dis (i : V) (mi : i∈u) : i∉v := fun mv => (mem i).mp mv mi
  obtain ⟨t,_,_⟩ := fresh (bans := []) nu (by simp; omega)
  by_cases ex : ∃ c d, c∈u ∧ d∈v ∧ B c d
  · obtain ⟨c,d,mc,md,e⟩ := ex
    refine ⟨by omega,⟨⟨⟨u,v,su,sv,nu,nv,mem⟩,c,d,pure,?_⟩⟩⟩
    intro a b ma mb f
    change a∈u at ma; change b∈v at mb
    by_cases ac : a=c
    · subst a; refine ⟨rfl,?_⟩
      exact Classical.byContradiction (fun bd => no (forkCliqueCycle s.2.1 nv cv
        (dis c mc) mb md bd f e (by omega) (by omega)))
    by_cases bd : b=d
    · subst b; exact False.elim (no (forkCliqueCycle s.2.1 nu cu ((mem d).mp md)
        ma mc ac (s.2.1.2 _ _ f) (s.2.1.2 _ _ e) (by omega) (by omega)))
    have cyc := doubleCliqueCycle s.2.1 nu nv dis cu cv ma mc mb md ac bd f e
      (t := 0) (s := 2*k-4) (by omega) (by omega)
    exact False.elim (no (by rwa [show 0+(2*k-4)+4=2*k by omega] at cyc))
  exact ⟨by omega,⟨⟨⟨u,v,su,sv,nu,nv,mem⟩,t,t,pure,fun i j mi mj e => False.elim (ex ⟨i,j,mi,mj,e⟩)⟩⟩⟩
#print axioms redBipartiteBalanced
end A5


