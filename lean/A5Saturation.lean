import A5CircClosure
namespace A5
variable {V : Type}
theorem degreeMono {G D : Graph V} (sub : ∀a b,G a b → D a b) (x : V) (U : List V) : degOn G x U≤degOn D x U := by
  induction U with
  | nil => simp
  | cons y ys ih =>
    rw [degCons,degCons]
    by_cases g : G x y
    · have h := sub _ _ g;simp [flagEdge,g,h,ih]
    · by_cases h : D x y <;> simp [flagEdge,g,h] <;> omega

theorem degreeStrict {G D : Graph V} (sub : ∀a b,G a b → D a b) {x y : V} (hit : D x y)
    (miss : ¬G x y) (U : List V) (m : y∈U) : degOn G x U<degOn D x U := by
  induction U with
  | nil => simp at m
  | cons z zs ih =>
    rw [degCons,degCons]
    rcases List.mem_cons.mp m with rfl|mt
    · have s:=degreeMono sub x zs;simp [flagEdge,miss,hit];omega
    · have v:=ih mt
      by_cases g : G x z
      · have h:=sub _ _ g;simp [flagEdge,g,h,v]
      · by_cases h : D x z <;> simp [flagEdge,g,h] <;> omega

theorem edgeMono {G D : Graph V} (sub : ∀a b,G a b → D a b) (U : List V) :
    edgeCount G U≤edgeCount D U := by
  induction U with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add (degreeMono sub x xs) ih

theorem edgeStrict {G D : Graph V} (sg : Simple G) (sd : Simple D)
    (sub : ∀a b,G a b → D a b) {x y : V} (hit : D x y) (miss : ¬G x y)
    (U : List V) (mx : x∈U) (my : y∈U) : edgeCount G U<edgeCount D U := by
  induction U with
  | nil => simp at mx
  | cons z zs ih =>
    change degOn G z zs+edgeCount G zs<degOn D z zs+edgeCount D zs
    rcases List.mem_cons.mp mx with rfl|mxs
    · have my' : y∈zs := (List.mem_cons.mp my).resolve_left (fun eq => sd.1 _ (eq▸hit))
      have d:=degreeStrict sub hit miss zs my';have e:=edgeMono sub zs;omega
    rcases List.mem_cons.mp my with rfl|my
    · have d:=degreeStrict sub (sd.2 _ _ hit) (fun h => miss (sg.2 _ _ h)) zs mxs;have e:=edgeMono sub zs;omega
    · have e:=ih mxs my;have d:=degreeMono sub z zs;omega

theorem edgesBound (G : Graph V) (U : List V) : edgeCount G U≤pairsN U.length := by
  induction U with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    change degOn G x xs+edgeCount G xs≤xs.length+pairsN xs.length
    exact Nat.add_le_add (List.length_filter_le ..) ih

def NoLarge (G : Graph V) (U : List V) (d : Nat) := ∀n,d≤n → ¬Nonempty (Cycle (OnSet G U) n)

theorem maximalLowDegree (H : Host V) {G : Graph V} (sg : Simple G) {d : Nat} (hd : 3≤d)
    (none : NoLarge G H.all d) :
    ∃D : Graph V, Simple D ∧ (∀a b,G a b → D a b) ∧ NoLarge D H.all d ∧
      ∀a b,a≠b → ¬D a b → degOn D a H.all+degOn D b H.all<H.all.length := by
  classical
  let P (n : Nat) := ∃D : Graph V, Simple D ∧ (∀a b,G a b → D a b) ∧ NoLarge D H.all d ∧ edgeCount D H.all=n
  have base : P (edgeCount G H.all) := ⟨G,sg,fun _ _ e => e,none,rfl⟩
  obtain ⟨b,_,⟨D,sd,sub,ban,eq⟩,mx⟩ := maxNatWitness (P:=P) ⟨_,edgesBound G H.all,base⟩
  refine ⟨D,sd,sub,ban,?_⟩
  intro x y ne miss
  apply Nat.lt_of_not_ge;intro sum
  let D' := addPair D x y
  have plus (a b) (e:D a b) : D' a b := .inl e
  have sd' : Simple D' := by
    refine ⟨fun a h => ?_,fun a b e => ?_⟩
    · rcases h with g|⟨ax,ay⟩|⟨ay,ax⟩;exact sd.1 _ g;exact ne (ax.symm.trans ay);exact ne (ax.symm.trans ay)
    · rcases e with g|⟨ax,by'⟩|⟨ay,bx⟩;exact .inl (sd.2 _ _ g);exact .inr (.inr ⟨by',ax⟩);exact .inr (.inl ⟨bx,ay⟩)
  have none' : NoLarge D' H.all d := by
    rintro n hn ⟨c⟩
    rcases circumferenceClosure sd H.nd sum (by omega) c with w|w
    · exact ban n hn w
    · exact ban (n+1) (by omega) w
  have max' := mx (edgeCount D' H.all) (edgesBound D' H.all)
    ⟨D',sd',fun a b e => plus _ _ (sub a b e),none',rfl⟩
  have strict := edgeStrict sd sd' plus (x:=x) (y:=y) (.inr (.inl ⟨rfl,rfl⟩)) miss H.all (H.full x) (H.full y)
  omega
#print axioms maximalLowDegree
end A5

