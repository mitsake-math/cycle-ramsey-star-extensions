import A5TripleHall
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1500000
variable {V : Type} [DecidableEq V]
/-- Every three distinct exterior vertices can be the first three of
one ordering of the entire exterior set. -/
theorem beginThree (g : V→V→List V) (X : List V) (nx : X.Nodup) {x y z : V}
    (nd : [x,y,z].Nodup) (sub : [x,y,z]⊆X) :
    ∃ t zs rest, (t::x::zs)⊆X ∧ (t::x::zs).Nodup ∧ zs.length+2=X.length ∧
        orderedGaps g x t zs=g x y::g y z::rest := by
  obtain ⟨nn,ll,mm⟩ := poolFacts X nx nd sub
  let rem := trianglePool X x y z
  have split (l : List V) : l=[] ∨ ∃ t ts,l=t::ts := by cases l with | nil => exact .inl rfl | cons t ts => exact .inr ⟨t,ts,rfl⟩
  obtain eq|⟨t,ts,eq⟩ := split rem
  · rw [show trianglePool X x y z=[] from eq] at ll
    refine ⟨z,[y],[],?_,?_,?_,rfl⟩
    · intro i mi; apply sub; simp at *; grind
    · simp at nd ⊢; grind
    simp at ll ⊢; omega
  change rem.Nodup at nn
  change rem.length+3=X.length at ll
  change ∀ v,v∈rem ↔ _ at mm
  rw [eq] at nn ll mm
  have tm := (mm t).mp (by simp)
  have ns := List.nodup_cons.mp nn
  have ff (i : V) (mi : i∈ts) := (mm i).mp (List.mem_cons_of_mem t mi)
  refine ⟨t,y::z::ts,orderedGaps g z t ts,?_,?_,?_,rfl⟩
  · intro i mi; simp only [List.mem_cons] at mi
    rcases mi with rfl|rfl|rfl|rfl|mi
    · exact tm.1
    · exact sub (by simp)
    · exact sub (by simp)
    · exact sub (by simp)
    exact (ff i mi).1
  · have ff' (i : V) (mi : i∈ts) : i≠x ∧ i≠y ∧ i≠z := by simpa using (ff i mi).2
    simp at nd tm; simp only [List.nodup_cons,List.mem_cons,not_or]; repeat' constructor <;> grind
  simp at ll ⊢; omega

/-- Fixed data of the remaining equal-target branch. -/
structure DFrame (R B : Graph V) (m : Nat) where
  sr : Simple R
  sb : Simple B
  cover : ∀ i j,i≠j → R i j ∨ B i j
  hm : 3≤m
  c : Cycle R (2*m+1)
  no1 : ¬Nonempty (Cycle R (2*m+2))
  no2 : ¬Nonempty (Cycle R (2*m+3))
  ban : ¬Nonempty (Cycle B (2*m+2))
  X : List V
  nx : X.Nodup
  lx : X.length=m
  off : ∀ t,t∈X → t∉c.s
structure ShiftTriangle {R B : Graph V} {m : Nat} (h : DFrame R B m) where
  a : V
  b : V
  d : V
  nd : [a,b,d].Nodup
  mem : [a,b,d]⊆h.c.s
  tri : IsCliqueOn B [a,b,d]
  access : ∀ t,t∈h.X → ∀ i j,i∈[a,b,d] → j∈[a,b,d] → i≠j → B t i ∨ B t j
def ShiftTriangle.pool {R B : Graph V} {m : Nat} {h : DFrame R B m} (D : ShiftTriangle h) := trianglePool h.c.s D.a D.b D.d
noncomputable def redUnion (R : Graph V) (u : List V) (x y : V) := gapOmissions R u x y
omit [DecidableEq V] in
theorem redUnionMem {R : Graph V} {u : List V} {x y t : V} :
    t∈redUnion R u x y ↔ t∈u ∧ (R x t ∨ R y t) := by simp [redUnion,gapOmissions,unionFlagOk]

/-- A form of the Hall equality not requiring the caller to supply
any order or gap permutation. -/
theorem consecutiveHall {R B : Graph V} {m : Nat} (h : DFrame R B m) (D : ShiftTriangle h)
    {x y z : V} (nd : [x,y,z].Nodup) (sub : [x,y,z]⊆h.X)
    (xy : (redUnion R D.pool x y).length≤m) (yz : (redUnion R D.pool y z).length≤m) :
    (redUnion R D.pool x y).length=m ∧ (redUnion R D.pool y z).length=m ∧
      ∀ t,t∈redUnion R D.pool x y ↔ t∈redUnion R D.pool y z := by
  obtain ⟨t,zs,rest,s,n,l,e⟩ := beginThree (gapChoices R D.pool) h.X h.nx nd sub
  have r := diagonalHallEquation h.sr h.sb h.cover h.hm h.c h.no1 h.no2 h.ban h.lx h.off
    D.nd D.mem D.tri D.access s n (l.trans h.lx) (x:=t) (y:=x) (i:=x) (j:=y) (p:=y) (q:=z) (rest:=rest)
    (by change (orderedGaps (gapChoices R D.pool) x t zs).Perm _; rw [e]; exact .refl _) xy yz
  exact ⟨r.1,r.2.1,r.2.2.1⟩
#print axioms consecutiveHall
end A5
