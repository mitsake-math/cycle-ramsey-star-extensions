import A5ComplementDegree
namespace A5
variable {V : Type}
theorem permSameLength {a b : List V} (nd : a.Nodup) (sub : a⊆b) (len : a.length=b.length) : a.Perm b := by
  classical
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    have mx := sub (List.mem_cons_self ..)
    have n:=List.nodup_cons.mp nd
    refine List.cons_perm_iff_perm_erase.mpr ⟨mx,ih n.2 ?_ ?_⟩
    · intro y m;have ne : y≠x := fun e => n.1 (e▸m)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem x m))
    · rw [List.length_erase_of_mem mx];simp at len;omega

theorem sumPerm {l t : List V} (p : l.Perm t) (f : V→Nat) : sumOn l f=sumOn t f := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (f x+·) ih
  | swap a b l => change f b+(f a+_)=f a+(f b+_);omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem cycSumNext {G : Graph V} {n : Nat} (c : Cycle G n) (f : V→Nat) :
    sumOn c.s (fun x => f (c.next x))=sumOn c.s f := by
  have nd : (c.s.map c.next).Nodup := List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun mx my ne eq => ne ((c.inv _ mx).symm.trans ((congrArg c.prev eq).trans (c.inv _ my)))) c.nd)
  have sub : c.s.map c.next⊆c.s := by
    intro t m;obtain ⟨x,mx,rfl⟩:=List.mem_map.mp m;exact c.inside x mx
  have p:=permSameLength nd sub (by simp)
  simpa [sumOn,List.map_map,Function.comp_def] using sumPerm p f

def cycleWindow (next : V→V) (f : V→Nat) : Nat→V→Nat
  | 0, _ => 0
  | t+1,a => f a+cycleWindow next f t (next a)

theorem windowSum {G : Graph V} {n : Nat} (c : Cycle G n) (f : V→Nat) (t : Nat) :
    sumOn c.s (cycleWindow c.next f t)=t*sumOn c.s f := by
  induction t with
  | zero => simp only [Nat.zero_mul];induction c.s with
            | nil => rfl
            | cons a l ih => change 0 + sumOn l _ = 0;omega
  | succ t ih =>
    change sumOn c.s (fun a => f a + cycleWindow c.next f t (c.next a))=_
    rw [sumAdd,cycSumNext,ih,Nat.add_mul];omega

noncomputable def marks (G : Graph V) (x y t : V) : Nat :=
    (if flagEdge G x t then 1 else 0)+(if flagEdge G y t then 1 else 0)

theorem marksSum (G : Graph V) (x y : V) (l : List V) :
    sumOn l (marks G x y)=degOn G x l+degOn G y l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change marks G x y a+sumOn l (marks G x y)=_
    rw [ih,degCons,degCons];unfold marks;omega

theorem windowDegreeBound {G : Graph V} {n : Nat} (c : Cycle G n) (x y : V) (t b : Nat)
    (win : ∀a,a∈c.s → cycleWindow c.next (marks G x y) t a≤b) :
    t*(degOn G x c.s+degOn G y c.s)≤n*b := by
  have h:=sumConstantLe c.s _ b win
  rwa [windowSum,marksSum,c.len] at h
#print axioms windowDegreeBound
end A5

