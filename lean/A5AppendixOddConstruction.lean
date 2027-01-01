import A5AppendixOddStructure
namespace A5.AppOdd
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
theorem balancedStarOdd {F : Graph V} (sf : Simple F) {s k : Nat}
    (odd : s % 2 = 1) (hk : 4 ≤ k) (p : Split V (k-1) (k-1))
    (a b : V) (ua : a ∈ p.u) (xb : b ∈ p.x)
    (wild : ∀ i j, F i j → Pair a b i j) :
    Attains F s k k := by
  let R : Graph V := fun i j => ¬(i ∈ p.u ↔ j ∈ p.u)
  let B : Graph V := fun i j => i ≠ j ∧ ((i ∈ p.u ↔ j ∈ p.u) ∨ F i j)
  have nb := (p.mem b).mp xb
  have rf : ∀ i j, F i j → R i j := by
    intro i j e
    rcases wild _ _ e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [R,ua,nb]
  refine ⟨R,B,p.u,[b],⟨fun _ h => h Iff.rfl,fun _ _ h e => h e.symm⟩,
    ⟨fun _ h => h.1 rfl,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · rintro i j ⟨ne,h|h⟩
    · exact ⟨Ne.symm ne,.inl h.symm⟩
    · exact ⟨Ne.symm ne,.inr (sf.2 _ _ h)⟩
  · intro i j ne
    by_cases h : i ∈ p.u ↔ j ∈ p.u
    · exact .inr ⟨ne,.inl h⟩
    exact .inl h
  · intro i j
    exact ⟨fun h => ⟨rf _ _ h,by rintro rfl;exact sf.1 i h,.inr h⟩,
      fun h => h.2.2.resolve_left h.1⟩
  · refine List.pairwise_append.mpr ⟨p.nu,by simp,?_⟩
    intro i hi j hj
    simp only [List.mem_singleton] at hj
    exact fun e => nb ((e.trans hj) ▸ hi)
  · simp [p.lu];omega
  · rintro ⟨c⟩
    let side := fun x : Option V => decide (x ∈ p.u.map some)
    have h := evenCycle c side (by
      intro x hx
      have he := c.edge _ hx
      generalize c.next x = y at he ⊢
      cases x <;> cases y <;> simp [adjoin,side,R] at he ⊢
      · exact he
      · exact he
      · exact he)
    omega
  · rintro ⟨c⟩
    have no := leafOff c none (some b) (by intro y;cases y <;> simp [adjoin])
      (by intro y;cases y <;> simp [adjoin])
    have agree := oneCross c (fun x => x ∈ p.u.map some) (some a) (some b) (by
      intro x hx
      have he := c.edge _ hx
      have hy := c.inside _ hx
      generalize c.next x = y at he hy ⊢
      cases x <;> cases y
      · exact False.elim (no hx)
      · exact False.elim (no hx)
      · exact False.elim (no hy)
      rcases he.2 with e|e
      · left; simpa using e
      · right; simpa [Pair] using wild _ _ e)
    by_cases sub : c.s ⊆ p.u.map some
    · have h := size_le c.nd sub
      rw [List.length_map,p.lu,c.len] at h
      omega
    have sub' : c.s ⊆ p.x.map some := by
      intro x hx
      have ne : x ∉ p.u.map some := fun e => sub (fun y hy => (agree x hx y hy).mp e)
      cases x
      · exact False.elim (no hx)
      · simpa [p.mem] using ne
    have h := size_le c.nd sub'
    rw [List.length_map,p.lx,c.len] at h
    omega


theorem singleSplitOdd {F : Graph V} (H : Host V) (sf : Simple F) {k : Nat}
    (hk : 4 ≤ k) (order : H.all.length = 2*k-2) (h : Single F) :
    ∃ (p : Split V (k-1) (k-1)) (a b : V),
      a ∈ p.u ∧ b ∈ p.x ∧ ∀ i j, F i j → Pair a b i j := by
  obtain ⟨a,b,ab,wild⟩ : ∃ a b, a ≠ b ∧ ∀ i j, F i j → Pair a b i j := by
    obtain ⟨a,b,w⟩ := h
    by_cases e : a = b
    · subst b
      obtain ⟨u,v,_,_,ne⟩ := twoRoots H.nd (by omega)
      refine ⟨u,v,ne,?_⟩
      intro i j f
      have eq := w i j f
      have : i = j := by unfold Pair at eq; grind
      subst j; exact False.elim (sf.1 i f)
    exact ⟨a,b,e,w⟩
  obtain ⟨l,nl,ll,sl⟩ := interiors H.nd (H.full a) (H.full b) ab
  let u := a :: l.take (k-2)
  have nu : u.Nodup := by
    simp at nl
    exact List.nodup_cons.mpr ⟨fun m => nl.1.2 (List.mem_of_mem_take m),
      nl.2.2.sublist (List.take_sublist ..)⟩
  have lu : u.length = k-1 := by simp [u]; omega
  let x := H.all.filter fun i => decide (i ∉ u)
  have mem : ∀ i, i ∈ x ↔ i ∉ u := by intro i; simp [x,H.full]
  have nx : x.Nodup := H.nd.sublist List.filter_sublist
  have lx : x.length = k-1 := by
    have length := cutLength H.all (fun i => decide (i ∉ u))
    have eq : ∀ i, i ∈ H.all.filter (fun i => !(decide (i ∉ u))) ↔ i ∈ u := by
      intro i; simp [H.full]
    have left := size_le nu (w := H.all.filter (fun i => !(decide (i ∉ u))))
      (fun i hi => (eq i).mpr hi)
    have right := size_le (H.nd.sublist (List.filter_sublist (p := fun i => !(decide (i ∉ u)))))
      (w := u) (fun i hi => (eq i).mp hi)
    unfold x
    omega
  refine ⟨⟨u,x,lu,lx,nu,nx,mem⟩,a,b,List.mem_cons_self ..,(mem b).mpr ?_,wild⟩
  simp at nl
  exact fun m => (List.mem_cons.mp m).elim (Ne.symm ab) (fun t => nl.2.1 (List.mem_of_mem_take t))

theorem flipAtt {F:Graph V} {a b t:Nat} (x:Attains F a b t) : Attains F b a t :=by
  obtain ⟨R,B,r,l,sr,sb,c,w,nd,len,nr,nb⟩:=x
  have h:=List.pairwise_append.mp nd
  exact ⟨B,R,l,r,sb,sr,fun i j ne=>(c i j ne).symm,fun i j=>(w i j).trans and_comm,
    List.pairwise_append.mpr ⟨h.2.1,h.1,fun x hx y hy=>Ne.symm (h.2.2 y hy x hx)⟩,
    by simpa [List.length_append,Nat.add_comm] using len,nb,nr⟩

theorem oddPairAttains (H:Host V) {F:Graph V} (sf:Simple F) {n s:Nat} (hn:4≤n) (odd:s%2=1)
    (order:H.all.length=2*n-2) (single:Single F) : Attains F n s n:=by
  obtain ⟨p,a,b,ma,mb,w⟩:=singleSplitOdd H sf hn order single
  exact flipAtt (balancedStarOdd sf odd hn p a b ma mb w)

theorem oddPairFeasible (H:Host V) {F:Graph V} (sf:Simple F) {n s:Nat} (hn:4≤n) (hs:3≤s)
    (le:s≤n) (odd:s%2=1) (order:H.all.length=2*n-2) : (∃R B,Safe F R B n s) ↔ Single F :=by
  refine ⟨fun ⟨R,B,h⟩=>singleOfSafe H hn hs le order h,fun h=>?_⟩
  exact App.forgetStar (by omega) hs (oddPairAttains H sf hn odd order h)
#print axioms balancedStarOdd
#print axioms singleSplitOdd
#print axioms flipAtt
#print axioms oddPairAttains
#print axioms oddPairFeasible
end A5.AppOdd
