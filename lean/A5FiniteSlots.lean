import A5Milestone4
namespace A5
set_option grind.warning false
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
def entry {n : Nat} (l : List V) (room : n≤l.length) (i : Fin n) : V := l[i.val]'(by have := i.isLt; omega)

omit [DecidableEq V] in
theorem entryInj {n : Nat} {l : List V} (nd : l.Nodup) (room : n≤l.length) (i j : Fin n)
    (eq : entry l room i=entry l room j) : i=j := by
  apply Fin.ext
  have bound (a : Fin n) : a.val<l.length := by have := a.isLt; omega
  have pw := List.pairwise_iff_getElem.mp nd
  by_cases lt : i.val<j.val
  · exact False.elim (pw i.val j.val (bound i) (bound j) lt eq)
  by_cases gt : j.val<i.val
  · exact False.elim (pw j.val i.val (bound j) (bound i) gt eq.symm)
  omega

theorem freshSlots (l bad : List V) (nl : l.Nodup) (n : Nat) (room : n+bad.length≤l.length) :
    ∃ f : Fin n → V, (∀ i j, f i=f j → i=j) ∧ (∀ i, f i∈l ∧ f i∉bad) := by
  let p (i : V) := decide (i∈bad)
  let q := l.filter (fun i => !(p i))
  have bound := size_le (nl.sublist (List.filter_sublist (p:=p))) (w:=bad) (by
    intro i mi; exact of_decide_eq_true (List.mem_filter.mp mi).2)
  have parts := cutLength l p
  have cap : n≤q.length := by change n≤(l.filter (fun i => !(p i))).length; omega
  refine ⟨entry q cap,entryInj (nl.sublist List.filter_sublist) cap,?_⟩
  intro i
  have mq : entry q cap i∈q := List.getElem_mem ..
  simpa [q,p] using mq

omit [DecidableEq V] in
theorem mapDistinct {α : Type} {f : α → V} (inj : ∀ i j, f i=f j → i=j) {l : List α} (nl : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (nl.imp (fun ne eq => ne (inj _ _ eq)))

omit [DecidableEq V] in
private theorem tenShuffle {x y z w a b c i j k : V} (h : [x,y,z,w,a,b,c,i,j,k].Nodup) :
    [x,a,b,c,y,i,z,j,w,k].Nodup := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,and_true] at h ⊢
  repeat' constructor <;> grind

theorem tenRoute {G : Graph V} (sg : Simple G) {x y z w a b c i j k : V}
    (nu : [x,y,z,w].Nodup) (in1 : [a,b,c].Nodup) (in2 : [i,j,k].Nodup)
    (dis1 : ∀ t, t∈[i,j,k] → t∉[a,b,c]) (dis2 : ∀ t, t∈[x,y,z,w] → t∉[a,b,c,i,j,k])
    (xa : G x a) (ab : G a b) (bc : G b c) (yc : G y c)
    (yi : G y i) (zi : G z i) (zj : G z j) (wj : G w j) (wk : G w k) (xk : G x k) : Nonempty (Cycle G 10) := by
  have ni : ([a,b,c]++[i,j,k]).Nodup := List.pairwise_append.mpr ⟨in1,in2,fun t mt u mu eq => dis1 u mu (eq ▸ mt)⟩
  have all : ([x,y,z,w]++[a,b,c,i,j,k]).Nodup := List.pairwise_append.mpr ⟨nu,ni,fun t mt u mu eq => dis2 t mt (eq ▸ mu)⟩
  exact closeChain (tenShuffle all) rfl (by decide)
    ⟨xa,ab,bc,sg.2 _ _ yc,yi,sg.2 _ _ zi,zj,sg.2 _ _ wj,wk,sg.2 _ _ xk⟩
#print axioms tenRoute
end A5
