import A5Predecessor
namespace A5
variable {V W : Type}
theorem mapSimpleCycle {G : Graph V} {D : Graph W} (f : V→W) (inj : ∀x y,f x=f y → x=y)
    (edges : ∀x y,G x y → D (f x) (f y)) {n : Nat} (big : 3≤n) (c : Cycle G n) : Nonempty (Cycle D n) := by
  classical
  obtain ⟨a,ma⟩:=List.exists_mem_of_length_pos (l:=c.s) (by rw [c.len];omega)
  let h:=iterateStep c.next a
  obtain ⟨ret,nn,_⟩:=cycleTrace c ma
  exact fromRun (fun i => f (h i)) big (congrArg f ret)
    (fun i j hi hj e => injectionRange nn hi hj (inj _ _ e))
    (fun i _ => edges _ _ (c.edge _ (traceInside c ma i)))

def finiteHost (n : Nat) : Host (Fin n) where
  all := List.finRange n
  nd := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq;simp only [List.getElem_finRange] at eq
    have z:=congrArg Fin.val eq;change i=j at z;omega
  full := by intro x;simp [List.finRange,List.mem_ofFn]

theorem fullStarOfAvoid (H : Host V) {G : Graph V} (sg : Simple G) {m d : Nat} (room:m+1≤H.all.length)
    (big : 3≤d) (red : ¬Nonempty (Cycle G d)) (blue : ¬Nonempty (Cycle (ComplementGraph G) d)) :
    Attains (fun _ _ : Fin m => False) d d m := by
  classical
  let w:=entry H.all room
  have iw:=entryInj H.nd room
  let label : Option (Fin m)→Fin (m+1) := fun
    | none => Fin.last m
    | some i => i.castSucc
  have il : ∀i j,label i=label j → i=j := by
    intro i j e;cases i with
    | none =>
      cases j with
      | none => rfl
      | some b => have z:=congrArg Fin.val e;change m=b.val at z;have:=b.isLt;omega
    | some a =>
      cases j with
      | none => have z:=congrArg Fin.val e;change a.val=m at z;have:=a.isLt;omega
      | some b => exact congrArg some (Fin.ext (congrArg (Fin.val (n:=m+1)) e))
  let u (i : Option (Fin m)):=w (label i)
  have inj (i j : Option (Fin m)) (e:u i=u j) : i=j :=il _ _ (iw _ _ e)
  let R (i j : Fin m):=G (u (some i)) (u (some j))
  let B (i j : Fin m):=ComplementGraph G (u (some i)) (u (some j))
  let test (i : Fin m):=flagEdge G (u none) (u (some i))
  let all := (finiteHost m).all
  let r:=all.filter test
  let b:=all.filter (fun i => !(test i))
  have pr : (r++b).Perm all := List.filter_append_perm _ _
  have sb:=simpleComplement sg
  have rb (i : Fin m) (h:i∈r) : G (u none) (u (some i)) := (flagEdge_iff ..).mp (List.mem_filter.mp h).2
  have bb (i : Fin m) (h:i∈b) : ComplementGraph G (u none) (u (some i)) := by
    refine ⟨fun e => Option.noConfusion (inj none (some i) e),?_⟩
    intro hit;have eq : test i=true := (flagEdge_iff ..).mpr hit
    have miss := (List.mem_filter.mp h).2;change (!(test i))=true at miss;simp [eq] at miss
  refine ⟨R,B,r,b,⟨fun i => sg.1 _,fun _ _ e => sg.2 _ _ e⟩,
    ⟨fun i => sb.1 _,fun _ _ e => sb.2 _ _ e⟩,?_,?_,pr.symm.nodup (finiteHost m).nd,
    pr.length_eq.trans List.length_finRange,?_,?_⟩
  · intro i j ne
    exact coverComplement G _ _ (fun e => ne (Option.some.inj (inj (some i) (some j) e)))
  · intro i j;exact ⟨False.elim,fun h => h.2.2 h.1⟩
  · rintro ⟨c⟩;apply red;apply mapSimpleCycle u inj (n:=d) _ big c
    intro i j e;cases i <;> cases j <;> first | exact e.elim | exact rb _ e | exact sg.2 _ _ (rb _ e) | exact e
  · rintro ⟨c⟩;apply blue;apply mapSimpleCycle u inj (n:=d) _ big c
    intro i j e;cases i <;> cases j <;> first | exact e.elim | exact bb _ e | exact sb.2 _ _ (bb _ e) | exact e
#print axioms fullStarOfAvoid
end A5

