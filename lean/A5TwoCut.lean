import A5Switch
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1800000
variable {V : Type} [DecidableEq V]

theorem chainReverse {G : Graph V} (sg : Simple G) {a b : V} {l : List V}
    (h : Chain G a l b) : Chain G b l.reverse a := by
  induction l generalizing a with
  | nil => exact sg.2 _ _ h
  | cons x xs ih =>
    rw [List.reverse_cons]
    exact chainAdd (w := []) (ih h.2) (sg.2 _ _ h.1)

omit [DecidableEq V] in
private theorem insertFresh {u v ext : List V} (nd : (u ++ v).Nodup)
    (nn : ext.Nodup) (dis : ∀ t, t ∈ ext → t ∉ u++v) :
    (u ++ (ext ++ v)).Nodup := by
  obtain ⟨nu,nv,uv⟩ := List.pairwise_append.mp nd
  exact List.pairwise_append.mpr ⟨nu,List.pairwise_append.mpr
    ⟨nn,nv,fun a ma b mb eq => dis a ma (List.mem_append.mpr (.inr (eq ▸ mb)))⟩,by
      intro a ma b mb eq
      rcases List.mem_append.mp mb with h|h
      · exact dis b h (List.mem_append.mpr (.inl (eq ▸ ma)))
      exact uv _ ma _ h eq⟩

/-- Cut two cycle edges and reverse the first intervening arc. The added
paths have internal vertices P,Q outside the original cycle, all distinct. -/
theorem twoCut {G : Graph V} (sg : Simple G) {n : Nat} (c : Cycle G n) {a : V}
    (ha : a ∈ c.s) {j : Nat} (lo : 2≤j) (hi : j+1<n)
    (P Q : List V) (fresh : (P++Q).Nodup) (off : ∀ v, v∈P++Q → v∉c.s)
    (head : Chain G a P (iterateStep c.next a j))
    (mid : Chain G (c.next a) Q (iterateStep c.next a (j+1))) :
    Nonempty (Cycle G (n+P.length+Q.length)) := by
  let f := iterateStep c.next a
  let first := List.range' 2 (j-2)
  let last := List.range' (j+2) (n-j-2)
  let keys := 0 :: j :: (first.reverse ++ 1 :: (j+1) :: last)
  have fa (i : Nat) (m : i∈first.reverse) : 2≤i ∧ i<j := by
    have h := List.mem_range'_1.mp (List.mem_reverse.mp m); omega
  have la (i : Nat) (m : i∈last) : j+2≤i ∧ i<n := by
    have h := List.mem_range'_1.mp m; omega
  have bound (i : Nat) (m : i∈keys) : i<n := by
    simp only [keys,List.mem_cons,List.mem_append] at m
    rcases m with rfl|rfl|h|rfl|rfl|h <;> first | omega | have := fa _ h; omega | have := la _ h; omega
  have nnF : first.reverse.Nodup := List.pairwise_reverse.mpr
    ((List.nodup_range' (s := 2) (n := j-2) ..).imp (fun h => Ne.symm h))
  have nnL : last.Nodup := List.nodup_range' ..
  have ns : (1::(j+1)::last).Nodup :=
    List.nodup_cons.mpr ⟨by intro h; rcases List.mem_cons.mp h with h|h
                            · omega
                            · have := (la 1 h).1; omega,
      List.nodup_cons.mpr ⟨fun m => by have := (la (j+1) m).1; omega,nnL⟩⟩
  have core : (first.reverse ++ 1::(j+1)::last).Nodup := List.pairwise_append.mpr ⟨nnF,ns,by
    intro i m t h eq; subst t; have := fa _ m; simp only [List.mem_cons] at h
    rcases h with h|h|h <;> first | omega | have := la _ h; omega⟩
  have boundInner (i : Nat) (m : i∈first.reverse ++ 1::(j+1)::last) : i≠0 ∧ i≠j := by
    simp only [List.mem_append,List.mem_cons] at m
    rcases m with h|h|h|h <;> first | omega | have := fa _ h; omega | have := la _ h; omega
  have nk : keys.Nodup := List.nodup_cons.mpr ⟨by
    intro h; rcases List.mem_cons.mp h with h|h
    · omega
    · exact (boundInner 0 h).1 rfl,
    List.nodup_cons.mpr ⟨fun h => (boundInner j h).2 rfl,core⟩⟩
  obtain ⟨ret,nn,_⟩ := cycleTrace c ha
  have old : (keys.map f).Nodup := List.pairwise_map.mpr <| List.Pairwise.imp_of_mem
    (fun mi mj ne eq => ne (injectionRange nn (bound _ mi) (bound _ mj) eq)) nk
  let U := (first.map f).reverse
  let T := last.map f
  let pre := [a,f j] ++ U ++ [f 1]
  let post := f (j+1) :: T
  have form : keys.map f = pre ++ post := by simp [pre,post,keys,U,T,List.map_reverse,List.append_assoc,f,iterateStep]
  have os : ∀ v, v∈pre++post → v∈c.s := by
    intro v h; rw [← form] at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact traceInside c ha i
  rw [form] at old
  obtain ⟨np,nq,pq⟩ := List.pairwise_append.mp fresh
  have insQ := insertFresh (u := pre) (v := post) (ext := Q) old nq
    (fun u hu m => off u (List.mem_append.mpr (.inr hu)) (os u m))
  let tail := f j :: (U ++ f 1 :: (Q ++ post))
  have clean : ([a]++tail).Nodup := by simpa [pre,tail,List.append_assoc] using insQ
  have insP := insertFresh (u := [a]) (v := tail) (ext := P) clean np (by
    intro u hu mem
    have e : u∈pre++post ∨ u∈Q := by
      simp only [pre,tail,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,false_or] at mem ⊢
      simpa only [or_assoc,or_left_comm,or_comm] using mem
    rcases e with m|m
    · exact off u (List.mem_append.mpr (.inl hu)) (os u m)
    exact pq _ hu _ m rfl)
  have ed (i : Nat) : G (f i) (f (i+1)) := c.edge _ (traceInside c ha i)
  have c1 := arcChain f ed 1 (j-2)
  rw [show 1+(j-2)+1=j by omega] at c1
  have c2 := arcChain f ed (j+1) (n-j-2)
  have endret : f n = a := ret
  rw [show j+1+(n-j-2)+1=n by omega,endret] at c2
  have back : Chain G (f j) U (f 1) := chainReverse sg c1
  have rest : Chain G (f (j+1)) T a := c2
  have route : Chain G a (P ++ tail) a := chainAdd head (chainAdd back (chainAdd mid rest))
  exact closeChain (a := a) (l := P++tail) insP (by simp [tail,U,post,T,first,last]; omega) (by omega) route

#print axioms twoCut
end A5
