import A5BrandtOnly
namespace A5
variable {V : Type}
theorem maximalLowDegreeList (U : List V) (nu : U.Nodup) {G : Graph V} (sg : Simple G) {d : Nat} (hd : 3≤d)
    (none : NoLarge G U d) :
    ∃D : Graph V, Simple D ∧ (∀a b,G a b → D a b) ∧ NoLarge D U d ∧
      ∀a b,a∈U → b∈U → a≠b → ¬D a b → degOn D a U+degOn D b U<U.length := by
  classical
  let P (n : Nat) := ∃D : Graph V, Simple D ∧ (∀a b,G a b → D a b) ∧ NoLarge D U d ∧ edgeCount D U=n
  have base : P (edgeCount G U) := ⟨G,sg,fun _ _ e => e,none,rfl⟩
  obtain ⟨b,_,⟨D,sd,sub,ban,eq⟩,maximum⟩ := maxNatWitness (P:=P) ⟨_,edgesBound G U,base⟩
  refine ⟨D,sd,sub,ban,?_⟩
  intro x y mx my ne miss
  apply Nat.lt_of_not_ge;intro sum
  let D' := addPair D x y
  have plus (a b) (e:D a b) : D' a b := .inl e
  have sd' : Simple D' := by
    refine ⟨fun a h => ?_,fun a b e => ?_⟩
    · rcases h with g|⟨ax,ay⟩|⟨ay,ax⟩;exact sd.1 _ g;exact ne (ax.symm.trans ay);exact ne (ax.symm.trans ay)
    · rcases e with g|⟨ax,by'⟩|⟨ay,bx⟩;exact .inl (sd.2 _ _ g);exact .inr (.inr ⟨by',ax⟩);exact .inr (.inl ⟨bx,ay⟩)
  have none' : NoLarge D' U d := by
    rintro n hn ⟨c⟩
    rcases circumferenceClosure sd nu sum (by omega) c with w|w
    · exact ban n hn w
    · exact ban (n+1) (by omega) w
  have max' := maximum (edgeCount D' U) (edgesBound D' U)
    ⟨D',sd',fun a b e => plus _ _ (sub a b e),none',rfl⟩
  have strict := edgeStrict sd sd' plus (x:=x) (y:=y) (.inr (.inl ⟨rfl,rfl⟩)) miss U mx my
  omega

variable [DecidableEq V]
theorem cliqueCycleList {G : Graph V} {X : List V} (nx : X.Nodup) (big : 3≤X.length)
    (cl : ∀x,x∈X → ∀y,y∈X → x≠y → G x y) : Nonempty (Cycle G X.length) := by
  match X,nx,big,cl with
  | [],_,h,_ => simp at h
  | [_],_,h,_ => simp at h
  | a::b::l,nd,big,cl =>
    have ne : a≠b:=fun e=>(List.nodup_cons.mp nd).1 (by simp [e])
    have ch:=cliqueChain nd (G:=G) (fun i j mi mj ij _ => cl _ mi _ mj ij)
    have p : (l++[b]).Perm (b::l) :=by simp
    exact closeChain (a:=a) (l:=l++[b]) ((p.cons a).symm.nodup nd) (by simp) big
      (chainAdd ch (show Chain G b [] a from cl b (by simp) a (by simp) (Ne.symm ne)))

theorem gapAfterClique {G : Graph V} {L : Nat} (c : Cycle G L) (sg : Simple G) (long : MaxCycleAt G L)
    {X : List V} (nx : X.Nodup) (cl : ∀x,x∈X → ∀y,y∈X → x≠y → G x y)
    (off : ∀i,i∈X → i∉c.s) (len : X.length≤L) (big : 3≤L)
    {x y a : V} (mx : x∈X) (my : y∈X) (xy : x≠y) (ma : a∈c.s) (xa : G x a)
    (d : Nat) (lo : 1≤d) (hi : d≤X.length) : ¬G y (iterateStep c.next a d) := by
  intro yb
  obtain ⟨w,p,ch⟩:=cliqueMarkPath sg nx cl mx my xy xa yb
  have nd:=p.symm.nodup nx;have sz:=p.length_eq
  have dis (i:V) (mi:i∈w):i∉c.s:=off i (p.subset mi)
  by_cases late : d=L
  · subst d
    have rett:iterateStep c.next a L=a:=(cycleTrace c ma).1
    rw [rett] at ch
    have na : a∉w :=fun m=>dis a m ma
    exact long (L+1) (by omega) (closeChain (List.nodup_cons.mpr ⟨na,nd⟩) (by simp;omega) (by omega) ch)
  · have z:=replaceArc c ma lo (by omega) w nd dis ch (by omega)
    exact long _ (by omega) z

/-- Nonconsecutive marked indices on an interval have at most half the
interval's length rounded upwards. -/
theorem lineIndependent (f : Nat→Bool) (anti : ∀i,f i=true → f (i+1)=false) (a n : Nat) :
    2*((List.range' a n).filter f).length≤n+1 := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => cases h:f a <;> simp [List.range'_succ,List.filter_cons,h]
      | succ n =>
        have z:=ih n (by omega) (a+1+1)
        rw [List.range'_succ,List.range'_succ]
        by_cases h:f a=true
        · have j:=anti a h;simp [List.filter_cons,h,j];omega
        · simp [List.filter_cons,h];split <;> simp_all <;> omega

#print axioms gapAfterClique
#print axioms lineIndependent
end A5

