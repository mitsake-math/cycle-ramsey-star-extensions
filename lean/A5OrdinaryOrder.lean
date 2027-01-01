import A5OrdinaryMax
namespace A5
variable {V:Type}
theorem fullStarDifferentTargets (H : Host V) {G : Graph V} (sg : Simple G) {m d s : Nat} (room:m+1≤H.all.length)
    (big : 3≤d) (bs : 3≤s) (red : ¬Nonempty (Cycle G d)) (blue : ¬Nonempty (Cycle (ComplementGraph G) s)) :
    Attains (fun _ _ : Fin m => False) d s m := by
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
  · rintro ⟨c⟩;apply blue;apply mapSimpleCycle u inj (n:=s) _ bs c
    intro i j e;cases i <;> cases j <;> first | exact e.elim | exact bb _ e | exact sb.2 _ _ (bb _ e) | exact e
#print axioms fullStarDifferentTargets

def OrdinaryCritical (n s m:Nat) :=
  (∃G:Graph (Fin m), Simple G ∧ ¬Nonempty (Cycle G n) ∧ ¬Nonempty (Cycle (ComplementGraph G) s)) ∧
  (∀(W:Type) (H:Host W) (G:Graph W),Simple G → m+1≤H.all.length →
     Nonempty (Cycle G n) ∨ Nonempty (Cycle (ComplementGraph G) s))

theorem ordinaryCriticalOfStar {n s m d:Nat} (hn:3≤n) (hs:3≤s) (dm:d<m)
    (maxi:Maximum (fun (_ _:Fin m)=>False) n s d) : OrdinaryCritical n s m:=by
  obtain ⟨att,upper⟩:=maxi
  obtain ⟨R,B,r,b,sr,_sb,cover,wild,_,_,nr,nb⟩:=att
  constructor
  · refine ⟨R,sr,?_,?_⟩
    · rintro ⟨c⟩;exact nr (mapSimpleCycle some (fun _ _ h=>Option.some.inj h) (fun _ _ e=>e) hn c)
    · rintro ⟨c⟩;apply nb;apply mapSimpleCycle some (fun _ _ h=>Option.some.inj h) _ hs c
      intro i j e;exact (cover i j e.1).resolve_left e.2
  · intro W H G sg size
    by_cases a:Nonempty (Cycle G n)
    · exact .inl a
    · right;apply Classical.byContradiction;intro b
      exact Nat.not_le_of_gt dm (upper m (fullStarDifferentTargets H sg size hn hs a b))

theorem ordinaryCycleOrderFromPenultimate {k n:Nat} (hk:3≤k) (hn:2*k≤n)
    (pen:DensePenultimateInput (Fin (CriticalSize n k))) : OrdinaryCritical n (2*k) (CriticalSize n k) :=by
  let H:=finiteHost (CriticalSize n k)
  have eq:H.all.length=CriticalSize n k:=List.length_finRange
  have mx:=ordinaryMaximumFromPenultimate H hk hn eq pen
  apply ordinaryCriticalOfStar (by omega) (by omega) _ mx
  unfold CriticalSize;split <;> split <;> omega
#print axioms ordinaryCycleOrderFromPenultimate
end A5

