import A5Partition
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1200000
variable {V : Type} [DecidableEq V]

def IsCliqueOn (G : Graph V) (u : List V) := ∀ a b, a∈u → b∈u → a≠b → G a b

theorem shortCliquePath {G : Graph V} {u : List V} (nd : u.Nodup) (sc : IsCliqueOn G u)
    {a b : V} (ma : a∈u) (mb : b∈u) (ab : a≠b) {t : Nat} (room : t+2≤u.length) :
    ∃ w, Chain G a w b ∧ (a::b::w).Nodup ∧ w.length=t ∧ (a::b::w)⊆u := by
  obtain ⟨w,nw,sz,sw⟩ := interiors nd ma mb ab
  have sl : (a::b::w.take t).Sublist (a::b::w) := ((List.take_sublist ..).cons₂ _).cons₂ _
  have nn := nw.sublist sl
  have sub : (a::b::w.take t) ⊆ u := fun _ m => sw (sl.subset m)
  exact ⟨_,cliqueChain nn (fun i j mi mj ne _ => sc i j (sub mi) (sub mj) ne),
    nn,by rw [List.length_take,Nat.min_eq_left (by omega)],sub⟩

theorem cliqueCycle {G : Graph V} {u : List V} (nd : u.Nodup) (sc : IsCliqueOn G u)
    {d : Nat} (big : 3≤d) (room : d≤u.length) : Nonempty (Cycle G d) := by
  obtain ⟨a,ma,_⟩ := fresh (bans := []) nd (by simp; omega)
  obtain ⟨b,mb,ne⟩ := fresh (bans := [a]) nd (by simp; omega)
  have ab : a≠b := by simpa [ne_comm] using ne
  obtain ⟨w,hw,nw,lw,_⟩ := shortCliquePath nd sc mb ma (Ne.symm ab) (t := d-2) (by omega)
  exact closeChain (a := a) (l := b::w) (by simp only [List.nodup_cons,List.mem_cons,not_or] at nw ⊢; grind)
    (by simp; omega) big ⟨sc a b ma mb ab,hw⟩

theorem forkCliqueCycle {G : Graph V} (sg : Simple G) {u : List V}
    (nd : u.Nodup) (sc : IsCliqueOn G u) {z a b : V} (off : z∉u)
    (ma : a∈u) (mb : b∈u) (ab : a≠b) (za : G z a) (zb : G z b)
    {d : Nat} (big : 3≤d) (room : d-1≤u.length) : Nonempty (Cycle G d) := by
  obtain ⟨w,hw,nw,lw,sw⟩ := shortCliquePath nd sc mb ma (Ne.symm ab) (t := d-3) (by omega)
  have dw : (a::z::b::w).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or] at nw ⊢
    have zw : z∉w := fun m => off (sw (by simp [m]))
    grind
  exact closeChain (a := a) (l := z::b::w) dw (by simp; omega) big ⟨sg.2 _ _ za,zb,hw⟩

theorem doubleCliqueCycle {G : Graph V} (sg : Simple G) {u v : List V}
    (nu : u.Nodup) (nv : v.Nodup) (dis : ∀ t, t∈u → t∉v)
    (cu : IsCliqueOn G u) (cv : IsCliqueOn G v) {a b x y : V}
    (ma : a∈u) (mb : b∈u) (mx : x∈v) (my : y∈v) (ab : a≠b) (xy : x≠y)
    (ax : G a x) (by' : G b y) {t s : Nat}
    (ru : t+2≤u.length) (rv : s+2≤v.length) : Nonempty (Cycle G (t+s+4)) := by
  obtain ⟨l,hl,nl,ll,sl⟩ := shortCliquePath nu cu mb ma (Ne.symm ab) ru
  obtain ⟨r,hr,nr,lr,ss⟩ := shortCliquePath nv cv mx my xy rv
  let pre := [a,x] ++ r ++ [y]
  have dis' (i : V) (mi : i∈r) : i∈v := ss (by simp [mi])
  have dis'' (i : V) (mi : i∈l) : i∈u := sl (by simp [mi])
  have cross (i : V) (mi : i∈u) : i≠x ∧ i≠y ∧ i∉r := ⟨fun eq => dis i mi (eq ▸ mx),
    fun eq => dis i mi (eq ▸ my),fun m => dis i mi (dis' i m)⟩
  have nz : (a::x::(r++y::b::l)).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or] at nr nl
    have inner : (r ++ y::b::l).Nodup := by
      apply List.pairwise_append.mpr
      refine ⟨nr.2.2,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨nl.1.2,nl.2.2⟩⟩,?_⟩
      · simp only [List.mem_cons,not_or]
        exact ⟨Ne.symm (cross b mb).2.1, fun h => dis y (dis'' y h) my⟩
      intro i mi j mj eq; subst j
      rcases List.mem_cons.mp mj with rfl|mj; exact nr.2.1 mi
      rcases List.mem_cons.mp mj with rfl|mj; exact (cross _ mb).2.2 mi
      exact dis i (dis'' i mj) (dis' i mi)
    have ca := cross a ma; have cb := cross b mb
    simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at ⊢
    change _ ∧ _ ∧ (r++y::b::l).Nodup
    exact ⟨⟨ca.1,ca.2.2,ca.2.1,ab,nl.2.1⟩,
      ⟨nr.1.2,xy,Ne.symm cb.1,fun h => dis x (dis'' x h) mx⟩,inner⟩
  have route : Chain G a (x::(r++y::b::l)) a := ⟨ax,chainAdd hr ⟨sg.2 _ _ by',hl⟩⟩
  exact closeChain nz (by simp; omega) (by omega) route

#print axioms cliqueCycle
#print axioms forkCliqueCycle
#print axioms doubleCliqueCycle
end A5

