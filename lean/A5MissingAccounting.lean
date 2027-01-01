import A5PairInsertion
namespace A5
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V]
noncomputable def missed (G : Graph V) (A B : List V) := sumOn A (fun a=>degOn (fun i j=>¬G i j) a B)
theorem sumMark (F : Graph V) (v : V) (L : List V) : sumOn L (fun a=>if flagEdge F v a then 1 else 0)=degOn F v L := by
  induction L with
  | nil => rfl
  | cons a l ih => change (if flagEdge F v a then 1 else 0)+sumOn l _=_;rw [degCons,ih]

theorem missedSwap {G : Graph V} (sg : Simple G) (A B : List V) : missed G A B=missed G B A := by
  let F (i j : V):=¬G i j
  have sy (i j : V) : flagEdge F i j=flagEdge F j i := by
    simp only [flagEdge,decide_eq_decide];exact not_congr ⟨sg.2 _ _,sg.2 _ _⟩
  induction A with
  | nil => change 0=sumOn B (fun i=>degOn F i []);induction B with
           | nil => rfl
           | cons a b ih => exact (show 0=0+sumOn b _ by omega)
  | cons a A ih =>
    change degOn F a B+missed G A B=sumOn B (fun j=>degOn F j (a::A))
    have eq := sumCong B (f:=fun j=>degOn F j (a::A)) (g:=fun j=>(if flagEdge F a j then 1 else 0)+degOn F j A)
      (fun j _=>by change degOn F j (a::A)=_;rw [degCons,sy j a])
    rw [eq,sumAdd,sumMark,ih];rfl

theorem missedErase {G : Graph V} (A B : List V) (x : V) (mx:x∈A) :
    missed G A B=degOn (fun i j=>¬G i j) x B+missed G (A.erase x) B :=
  sumPerm (List.perm_cons_erase mx) _

theorem missingPositive {G : Graph V} {x y : V} {B : List V} (my:y∈B) (no:¬G x y) :
    0<degOn (fun i j=>¬G i j) x B := by
  apply List.length_pos_of_mem (a:=y);exact List.mem_filter.mpr ⟨my,(flagEdge_iff ..).mpr no⟩

theorem positiveSum (A : List V) (f : V→Nat) (h : ∀a,a∈A → 0<f a) : A.length≤sumOn A f := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons a A ih =>
    have u:=h a (by simp);have w:=ih (fun i m=>h i (by simp [m]))
    change A.length+1≤f a+sumOn A f;omega

theorem universalSpare {G : Graph V} {A B : List V} (na : A.Nodup) {a : V} (ma:a∈A)
    (budget : missed G A B+2≤A.length) : ∃x,x∈A ∧ x≠a ∧ ∀y,y∈B → G x y := by
  classical
  apply Classical.byContradiction;intro none
  have h (x:V) (mx:x∈A.erase a) : 0<degOn (fun i j=>¬G i j) x B :=by
    obtain ⟨ne,mem⟩:=na.mem_erase_iff.mp mx
    have bad : ∃y,y∈B ∧ ¬G x y:=by
      apply Classical.byContradiction;intro yes
      exact none ⟨x,mem,ne,fun y m=>Classical.byContradiction (fun miss=>yes ⟨y,m,miss⟩)⟩
    obtain ⟨y,my,no⟩:=bad;exact missingPositive my no
  have w:=positiveSum (A.erase a) _ h
  change (A.erase a).length≤missed G (A.erase a) B at w
  rw [List.length_erase_of_mem ma] at w
  have e:=missedErase (G:=G) A B a ma;omega

theorem deleteTwoCost {G : Graph V} (sg : Simple G) {A B : List V} {x y z : V}
    (mx:x∈A) (my:y∈B) (mz:z∈A) (miss : ¬G z y) :
    missed G (A.erase x) (B.erase y)+1≤missed G A B := by
  have h:=missedErase (G:=G) B A y my
  have b:=missingPositive mz (fun e=>miss (sg.2 _ _ e))
  rw [←missedSwap sg A B,missedSwap sg (B.erase y) A] at h
  have e:=missedErase (G:=G) A (B.erase y) x mx
  omega

theorem neighborsPlusHoles (G : Graph V) (v : V) (l : List V) :
    degOn G v l+degOn (fun i j=>¬G i j) v l=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [degCons,degCons,List.length_cons]
    by_cases e:G v a <;> simp [flagEdge,e] <;> omega
#print axioms universalSpare
end A5

