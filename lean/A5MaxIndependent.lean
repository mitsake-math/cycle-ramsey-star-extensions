import A5ConsecutiveHall
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1500000
variable {V : Type} [DecidableEq V]
theorem oneMissing {A W : List V} (na : A.Nodup) (nw : W.Nodup) (sub : A⊆W) (len : A.length+1=W.length) :
    ∃ t,t∈W ∧ t∉A ∧ ∀ j,j∈W → j∉A → j=t := by
  obtain ⟨t,mt,nt⟩ := fresh (bans:=A) nw (by omega)
  have sub' : A⊆W.erase t := by intro i mi; exact nw.mem_erase_iff.mpr ⟨fun e => nt (e ▸ mi),sub mi⟩
  have ll := List.length_erase_of_mem mt
  have f := fullBySize na (nw.erase t) sub' (by omega)
  exact ⟨t,mt,nt,fun j mj nj => Classical.byContradiction (fun ne => nj (f _ (nw.mem_erase_iff.mpr ⟨ne,mj⟩)))⟩

/-- The complement of a maximum independent set on an odd cycle is
covered by its two shifted copies. Each misses just one point, and
their two missed points are different. -/
theorem oddIndependentShifts {R : Graph V} {m : Nat} (c : Cycle R (2*m+1)) (T : List V)
    (nt : T.Nodup) (st : T⊆c.s) (lt : T.length=m) (ind : ∀ i,i∈T → c.next i∉T) :
    let W := c.s.filter (fun t => decide (t∉T))
    ∃ a b, a∈W ∧ b∈W ∧ a≠b ∧ (∀ i,i∈W → (i∈T.map c.next ↔ i≠a)) ∧
      (∀ i,i∈W → (i∈T.map c.prev ↔ i≠b)) ∧ W.length=m+1 := by
  let W := c.s.filter (fun t => decide (t∉T))
  have mw (i : V) : i∈W ↔ i∈c.s ∧ i∉T := by simp [W]
  have wN : W.Nodup := c.nd.sublist List.filter_sublist
  have t' : (c.s.filter (fun t => decide (t∈T))).length=T.length := by
    apply Nat.le_antisymm
    · apply size_le (c.nd.sublist List.filter_sublist); intro i mi; simpa using (List.mem_filter.mp mi).2
    apply size_le nt; intro i mi; exact List.mem_filter.mpr ⟨st mi,by simp [mi]⟩
  have cs := c.len
  have cl := cutLength c.s (fun t => decide (t∈T))
  have neg : (fun t => !(decide (t∈T))) = (fun t => decide (t∉T)) := by funext t; simp
  rw [neg,t'] at cl
  have lw : W.length=m+1 := by unfold W; omega
  have mn (i : V) (hi : i∈T) : c.next i∈W := (mw _).mpr ⟨c.inside _ (st hi),ind i hi⟩
  have mp (i : V) (hi : i∈T) : c.prev i∈W := by
    obtain ⟨old,back⟩ := cyclePrev c i (st hi)
    refine (mw _).mpr ⟨old,fun z => ind _ z (by rwa [back])⟩
  have linj (i j : V) (mi : i∈T) (mj : j∈T) (e : c.next i=c.next j) : i=j :=
    (c.inv i (st mi)).symm.trans ((congrArg c.prev e).trans (c.inv j (st mj)))
  have rinj (i j : V) (mi : i∈T) (mj : j∈T) (e : c.prev i=c.prev j) : i=j :=
    (cyclePrev c i (st mi)).2.symm.trans ((congrArg c.next e).trans (cyclePrev c j (st mj)).2)
  have endp (f : V→V) (inj : ∀ i j,i∈T → j∈T → f i=f j → i=j) (into : ∀ i,i∈T → f i∈W) :
      ∃ a,a∈W ∧ a∉T.map f ∧ ∀ i,i∈W → (i∈T.map f ↔ i≠a) := by
    have nn : (T.map f).Nodup := List.pairwise_map.mpr (nt.imp_of_mem (fun mi mj ne eq => ne (inj _ _ mi mj eq)))
    obtain ⟨a,ma,na,uniq⟩ := oneMissing nn wN (by intro j mj; obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mj; exact into i mi)
      (by simp [lt,lw])
    exact ⟨a,ma,na,fun i mi => ⟨fun h e => na (e ▸ h),fun ne => Classical.byContradiction (fun n => ne (uniq i mi n))⟩⟩
  obtain ⟨a,ma,na,A⟩ := endp c.next linj mn
  obtain ⟨b,mb,nb,B⟩ := endp c.prev rinj mp
  refine ⟨a,b,ma,mb,?_,A,B,lw⟩
  rintro rfl
  obtain ⟨ac,at'⟩ := (mw a).mp ma
  have nw' : c.next a∈W := (mw _).mpr ⟨c.inside _ ac,fun ht => nb (List.mem_map.mpr ⟨_,ht,c.inv a ac⟩)⟩
  have ne : c.next a≠a := by
    intro e; have hi := c.inv a ac; rw [e] at hi
    exact c.diff a ac (e.trans hi.symm)
  obtain ⟨u,mu,eq⟩ := List.mem_map.mp ((A _ nw').mpr ne)
  have ua : u=a := (c.inv u (st mu)).symm.trans ((congrArg c.prev eq).trans (c.inv a ac))
  exact at' (ua ▸ mu)

/-- If every pair of points of T has a common exterior red neighbour,
both shifted copies are blue cliques, hence W misses at most one edge. -/
theorem blueCoreOneFault {R B : Graph V} {m : Nat} (h : DFrame R B m) (T : List V)
    (nt : T.Nodup) (st : T⊆h.c.s) (lt : T.length=m) (ind : ∀ i,i∈T → h.c.next i∉T)
    (together : ∀ i j,i∈T → j∈T → i≠j → ∃ x,x∈h.X ∧ R x i ∧ R x j) :
    let W := h.c.s.filter (fun t => decide (t∉T))
    ∃ a b, a∈W ∧ b∈W ∧ a≠b ∧ W.length=m+1 ∧ (∀ i j,i∈W → j∈W → i≠j → ¬B i j → Pair a b i j) := by
  obtain ⟨a,b,ma,mb,ab,A,B',lw⟩ := oddIndependentShifts h.c T nt st lt ind
  refine ⟨a,b,ma,mb,ab,lw,?_⟩
  intro i j mi mj ne bad
  have shift (f : V→V) (ok : f=h.c.next ∨ f=h.c.prev) (hi : i∈T.map f) (hj : j∈T.map f) : False := by
    obtain ⟨s,ms,si⟩ := List.mem_map.mp hi; obtain ⟨t,mt,tj⟩ := List.mem_map.mp hj
    obtain ⟨x,mx,xs,xt⟩ := together s t ms mt (fun e => ne (si.symm.trans ((congrArg f e).trans tj)))
    have p := shiftsPure h.sr h.cover h.c (by have := h.hm; omega) h.no1 h.no2 (h.off x mx) (st ms) (st mt)
      (fun e => ne (si.symm.trans ((congrArg f e).trans tj))) xs xt
    rw [←si,←tj] at bad
    rcases ok with rfl|rfl; exact bad p.1.1
    exact bad p.2.1
  have n1 : i=a ∨ j=a := Classical.or_iff_not_imp_left.mpr (fun na => Classical.byContradiction
    (fun nb => shift _ (.inl rfl) ((A _ mi).mpr na) ((A _ mj).mpr nb)))
  have n2 : i=b ∨ j=b := Classical.or_iff_not_imp_left.mpr (fun na => Classical.byContradiction
    (fun nb => shift _ (.inr rfl) ((B' _ mi).mpr na) ((B' _ mj).mpr nb)))
  unfold Pair; grind
#print axioms oddIndependentShifts
#print axioms blueCoreOneFault
end A5
