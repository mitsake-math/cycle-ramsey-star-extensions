import A5Hall
namespace A5
set_option grind.warning false
variable {V : Type} [DecidableEq V]
/-- Consecutive gap lists from x through the intermediate vertices to y. -/
def orderedGaps (g : V → V → List V) (x y : V) : List V → List (List V)
  | [] => [g x y]
  | z::zs => g x z::orderedGaps g z y zs
omit [DecidableEq V] in
theorem orderedLen (g : V→V→List V) (x y : V) (zs : List V) : (orderedGaps g x y zs).length=zs.length+1 := by
  induction zs generalizing x with
  | nil => rfl
  | cons z zs ih => simp [orderedGaps,ih]

omit [DecidableEq V] in
theorem permFit {ts us : List (List V)} (p : ts.Perm us) {xs : List V} (f : GapFit ts xs) :
    ∃ ys, xs.Perm ys ∧ GapFit us ys := by
  induction p generalizing xs with
  | nil => cases xs with
           | nil => exact ⟨[],.nil,True.intro⟩
           | cons => exact False.elim f
  | cons x p ih =>
    cases xs with
    | nil => exact False.elim f
    | cons y ys =>
      obtain ⟨u,pu,fu⟩ := ih f.2
      exact ⟨y::u,.cons y pu,f.1,fu⟩
  | swap x y zs =>
    cases xs with
    | nil => exact False.elim f
    | cons a bs =>
      cases bs with
      | nil => exact False.elim f.2
      | cons b cs => exact ⟨b::a::cs,.swap b a cs,f.2.1,f.1,f.2.2⟩
  | trans p q hi hj =>
    obtain ⟨u,pu,fu⟩ := hi f
    obtain ⟨v,pv,fv⟩ := hj fu
    exact ⟨v,pu.trans pv,fv⟩

omit [DecidableEq V] in
/-- Lift any system of different gap representatives to an actual
simple alternating path using the advertised vertex order. -/
theorem laceGaps {G : Graph V} (g : V→V→List V) (ins ext : List V)
    (edges : ∀ x y, x∈ext → y∈ext → ∀ z, z∈g x y → z∈ins ∧ G x z ∧ G z y)
    (dis : ∀ x, x∈ext → x∉ins) {x y : V} {zs picks : List V}
    (sub : (x::y::zs)⊆ext) (nz : (x::y::zs).Nodup)
    (fit : GapFit (orderedGaps g x y zs) picks) (np : picks.Nodup) :
    ∃ w, Chain G x w y ∧ w.Nodup ∧ w.length=2*zs.length+1 ∧
      (∀ a,a∈w → a∈zs ∨ a∈picks) ∧ ∀ a,a∈picks → a∈ins := by
  induction zs generalizing x picks with
  | nil =>
    cases picks with
    | nil => exact False.elim fit
    | cons p ps =>
      obtain ⟨m,l,r⟩ := edges x y (sub (by simp)) (sub (by simp)) p fit.1
      have empty : ps=[] := List.eq_nil_of_length_eq_zero (fitLength (ls:=[]) fit.2)
      subst ps
      exact ⟨[p],⟨l,r⟩,by simp,rfl,by simp,by simpa using m⟩
  | cons z zs ih =>
    cases picks with
    | nil => exact False.elim fit
    | cons p ps =>
      have mt := sub (show z∈x::y::z::zs by simp)
      have ne := (List.nodup_cons.mp np).1
      obtain ⟨mp,e1,e2⟩ := edges x z (sub (by simp)) mt p fit.1
      have sub' : (z::y::zs)⊆ext := by intro j mj; apply sub; simp only [List.mem_cons] at *; grind
      have ns : (z::y::zs).Nodup := by simp only [List.nodup_cons,List.mem_cons,not_or] at nz ⊢; grind
      obtain ⟨w,hw,nw,lw,sw,pi⟩ := ih sub' ns fit.2 (List.nodup_cons.mp np).2
      have zi := dis z mt
      have pz : p∉zs := fun h => dis _ (sub' (by simp [h])) mp
      have pw : p∉w := fun h => (sw p h).elim pz ne
      have zrest : z∉zs := fun h => (List.nodup_cons.mp ns).1 (by simp [h])
      have zw : z∉w := fun h => (sw z h).elim zrest (fun m => zi (pi z m))
      refine ⟨p::z::w,⟨e1,e2,hw⟩,by simp [show p≠z from fun e => zi (e ▸ mp),pw,zw,nw],by simp; omega,?_,?_⟩
      · intro i mi; rcases List.mem_cons.mp mi with rfl|mi; exact .inr (by simp)
        rcases List.mem_cons.mp mi with rfl|mi; exact .inl (by simp)
        exact (sw i mi).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      intro i mi; rcases List.mem_cons.mp mi with rfl|mi; exact mp
      exact pi i mi

/-- A triangle at the endpoints and an SDR for the ordered gaps yield
a simple cycle of exactly twice the exterior order plus two. -/
theorem closeTriangleFit {G : Graph V} (sg : Simple G) (g : V→V→List V) (ins ext : List V)
    (edges : ∀ x y, x∈ext → y∈ext → ∀ z, z∈g x y → z∈ins ∧ G x z ∧ G z y)
    (dis : ∀ x, x∈ext → x∉ins) {x y a b c : V} {zs picks : List V}
    (sub : (x::y::zs)⊆ext) (nz : (x::y::zs).Nodup)
    (fit : GapFit (orderedGaps g y x zs) picks) (np : picks.Nodup)
    (nd3 : [a,b,c].Nodup) (fresh3 : ∀ t,t∈[a,b,c] → t∉ins ∧ t∉ext)
    (e1 : G x a) (e2 : G a b) (e3 : G b c) (e4 : G y c) :
    Nonempty (Cycle G (2*(zs.length+2)+2)) := by
  have sub' : (y::x::zs)⊆ext := by intro i mi; apply sub; simp only [List.mem_cons] at *; grind
  have nz' : (y::x::zs).Nodup := by simp only [List.nodup_cons,List.mem_cons,not_or] at nz ⊢; grind
  obtain ⟨w,hw,nw,lw,sw,pi⟩ := laceGaps g ins ext edges dis sub' nz' fit np
  have cx := sub (show x∈x::y::zs by simp); have cy := sub (show y∈x::y::zs by simp)
  have fa := fresh3 a (by simp); have fb := fresh3 b (by simp); have fc := fresh3 c (by simp)
  have zs' : ∀ i, i∈zs → i∈ext := fun i mi => sub (by simp [mi])
  have avoid (i : V) (old : i∉ins) (new : i∉ext) : i∉w := fun h => (sw i h).elim (fun m => new (zs' i m)) (fun m => old (pi i m))
  have endAvoid (i : V) (mi : i∈ext) (nn : i∉zs) : i∉w := fun h => (sw i h).elim nn (fun m => dis i mi (pi i m))
  simp only [List.nodup_cons,List.mem_cons,not_or] at nz
  have xw := endAvoid x cx nz.1.2; have yw := endAvoid y cy nz.2.1
  have aw := avoid a fa.1 fa.2; have bw := avoid b fb.1 fb.2; have cw := avoid c fc.1 fc.2
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd3
  have nn : (x::a::b::c::y::w).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or]; repeat' constructor <;> grind
  exact closeChain nn (by simp; omega) (by omega) ⟨e1,e2,e3,sg.2 _ _ e4,hw⟩
#print axioms laceGaps
#print axioms closeTriangleFit
end A5
