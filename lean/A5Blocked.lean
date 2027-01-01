import A5Partition
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1200000
variable {V : Type} [DecidableEq V]

/-- Alternate the remaining outside vertices with fresh accessible large-side
vertices. Leaves all prescribed vertices in the initial forbidden list untouched. -/
theorem pureTail {G : Graph V} {q m : Nat} (p : Split V q m) (sg : Simple G)
    (z : V) (full : ∀ x, x ∈ p.x → ∀ a, a ∈ p.u → a ≠ z → G x a)
    (x : V) (hx : x ∈ p.x) (xs : List V) (nx : xs.Nodup) (sub : xs ⊆ p.x)
    (ban : List V) (bz : z ∈ ban) (room : xs.length + ban.length ≤ q)
    (c : V) (mc : c ∈ p.u) (cz : c ≠ z) :
    ∃ w, Chain G c w x ∧ w.Nodup ∧ w.length = 2*xs.length ∧
      ∀ i, i ∈ w → i ∈ xs ∨ (i ∈ p.u ∧ i ∉ ban) := by
  induction xs generalizing ban c with
  | nil => exact ⟨[], sg.2 _ _ (full x hx c mc cz),by simp,rfl,by simp⟩
  | cons y ys ih =>
    obtain ⟨ny,nn⟩ := List.nodup_cons.mp nx
    have my := sub (List.mem_cons_self ..)
    have yu := (p.mem y).mp my
    obtain ⟨u,mu,bu⟩ := fresh (bans := ban) p.nu (by rw [p.lu]; simp at room; omega)
    have uz : u ≠ z := fun e => bu (e ▸ bz)
    have tail : ys ⊆ p.x := fun _ h => sub (List.mem_cons_of_mem _ h)
    obtain ⟨w,hw,nw,lw,mem⟩ := ih nn tail (u::ban) (by simp [bz])
      (by simp at room ⊢; omega) u mu uz
    have uw : u ∉ w := by
      intro hi; rcases mem u hi with h|⟨_,h⟩
      · exact (p.mem u).mp (tail h) mu
      · exact h (by simp)
    have yw : y ∉ w := by intro hi; rcases mem y hi with h|h; exact ny h; exact yu h.1
    refine ⟨y::u::w,⟨sg.2 _ _ (full y my c mc cz),full y my u mu uz,hw⟩,
      by simp [show y ≠ u from fun e => yu (e ▸ mu),yw,uw,nw],by simp; omega,?_⟩
    intro i hi
    simp only [List.mem_cons] at hi ⊢
    rcases hi with rfl|rfl|hi
    · exact .inl (.inl rfl)
    · exact .inr ⟨mu,bu⟩
    rcases mem i hi with h|⟨h,b⟩
    · exact .inl (.inr h)
    · exact .inr ⟨h, fun t => b (List.mem_cons_of_mem _ t)⟩

/-- One two-edge path in U whose endpoints are not the inaccessible vertex
closes to a forbidden 2m+2 cycle. Its middle is allowed to be inaccessible. -/
theorem blockedThree {G : Graph V} {q m : Nat} (p : Split V q m) (sg : Simple G)
    (z : V) (full : ∀ x, x ∈ p.x → ∀ a, a ∈ p.u → a ≠ z → G x a)
    (big : 2 ≤ m) (room : m+3 ≤ q) {a b c : V}
    (ma : a ∈ p.u) (mb : b ∈ p.u) (mc : c ∈ p.u) (az : a ≠ z) (cz : c ≠ z)
    (ac : a ≠ c) (e : G a b) (f : G b c) : Nonempty (Cycle G (2*m+2)) := by
  obtain ⟨x,hx,_⟩ := fresh (bans := []) p.nx (by rw [p.lx]; simp; omega)
  have lt := List.length_erase_of_mem hx
  have X := p.lx
  obtain ⟨w,hw,nw,lw,mem⟩ := pureTail p sg z full x hx (p.x.erase x) (p.nx.erase _)
    (List.erase_sublist ..).subset [z,a,b,c] (by simp) (by simp; omega) c mc cz
  have xu := (p.mem x).mp hx
  have avoid : ∀ i, i ∈ w → i ≠ x ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c := by
    intro i h; rcases mem i h with h|⟨h,t⟩
    · obtain ⟨ne,ix⟩ := p.nx.mem_erase_iff.mp h
      have := (p.mem i).mp ix; grind
    · simp at t; grind
  have ab : a ≠ b := by rintro rfl; exact sg.1 _ e
  have bc : b ≠ c := by rintro rfl; exact sg.1 _ f
  have nd : (x::a::b::c::w).Nodup := by simp only [List.nodup_cons,List.mem_cons] at *; grind
  exact closeChain nd (by simp; omega) (by omega) ⟨full x hx a ma az,e,f,hw⟩

theorem blockedFour {G : Graph V} {q m : Nat} (p : Split V q m) (sg : Simple G)
    (z : V) (full : ∀ x, x ∈ p.x → ∀ a, a ∈ p.u → a ≠ z → G x a)
    (big : 2 ≤ m) (room : m+3 ≤ q) {a b c d : V}
    (nd : [a,b,c,d].Nodup) (memU : [a,b,c,d] ⊆ p.u) (clean : z ∉ [a,b,c,d])
    (e : G a b) (f : G c d) : Nonempty (Cycle G (2*m+2)) := by
  obtain ⟨x,y,hx,hy,xy⟩ := twoRoots p.nx (by rw [p.lx]; omega)
  obtain ⟨xs,ns,lx,sub⟩ := interiors p.nx hx hy xy
  simp only [List.nodup_cons,List.mem_cons,not_or] at ns
  have sx : xs ⊆ p.x := fun _ h => sub (by simp [h])
  obtain ⟨w,hw,nw,lw,mw⟩ := pureTail p sg z full x hx xs ns.2.2 sx [z,a,b,c,d] (by simp)
    (by have := p.lx; simp; omega) d (memU (by simp)) (by simp at clean; grind)
  have u : a ∈ p.u ∧ b ∈ p.u ∧ c ∈ p.u ∧ d ∈ p.u :=
    ⟨memU (by simp),memU (by simp),memU (by simp),memU (by simp)⟩
  have xu := (p.mem x).mp hx
  have yu := (p.mem y).mp hy
  have avoid : ∀ i, i ∈ w → i ≠ x ∧ i ≠ y ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
    intro i h; rcases mw i h with h|⟨h,t⟩
    · have := (p.mem i).mp (sx h); grind
    · simp at t; grind
  have nn : (x::a::b::y::c::d::w).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd ⊢; grind
  exact closeChain nn (by have := p.lx; simp; omega) (by omega)
    ⟨full x hx a u.1 (by simp at clean; grind),e,sg.2 _ _ (full y hy b u.2.1 (by simp at clean; grind)),
    full y hy c u.2.2.1 (by simp at clean; grind),f,hw⟩

/-- With a blocked large-side vertex, safety and the raw cross-degree bound
already give all Type II inequalities, including at (6,6). -/
theorem typeIIFromBlocked {B : Graph V} {q m : Nat} (p : Split V q m)
    (sg : Simple B) (cr : Cross B p.u p.x) (big : 2 ≤ m) (room : m+3 ≤ q)
    (safe : ¬ Nonempty (Cycle B (2*m+2))) {z : V} (mz : z ∈ p.u)
    (no : ¬ Access B p.x z) : TypeII B p := by
  have full (x : V) (hx : x ∈ p.x) (a : V) (ma : a ∈ p.u) (az : a ≠ z) :=
    (cr x hx a z ma mz az).resolve_right (fun e => no ⟨x,hx,e⟩)
  have three := @blockedThree V _ B q m p sg z full big room
  have four := @blockedFour V _ B q m p sg z full big room
  obtain ⟨t,ht⟩ := pick (P := fun i => i ∈ p.u ∧ B z i) z (by
    intro a c ha hc ac
    have az : a ≠ z := by rintro rfl; exact sg.1 _ ha.2
    have cz : c ≠ z := by rintro rfl; exact sg.1 _ hc.2
    exact safe (three ha.1 mz hc.1 az cz ac (sg.2 _ _ ha.2) hc.2))
  refine ⟨z,mz,no,⟨t,fun i mi e => ht i ⟨mi,e⟩⟩,?_⟩
  by_cases ex : ∃ a b, a ∈ p.u ∧ b ∈ p.u ∧ a ≠ z ∧ b ≠ z ∧ B a b
  · obtain ⟨a,b,ma,mb,az,bz,e⟩ := ex
    refine ⟨a,b,?_⟩
    intro c d mc md cz dz f
    have ab : a ≠ b := by rintro rfl; exact sg.1 _ e
    have cd : c ≠ d := by rintro rfl; exact sg.1 _ f
    have unique (a b c : V) (ma : a ∈ p.u) (mb : b ∈ p.u) (mc : c ∈ p.u)
        (az : a ≠ z) (cz : c ≠ z) (ab : B a b) (bc : B b c) : a = c :=
      Classical.byContradiction (fun ac => safe (three ma mb mc az cz ac ab bc))
    by_cases ac : a = c
    · subst c; exact .inl ⟨rfl,(unique b a d mb ma md bz dz (sg.2 _ _ e) f).symm⟩
    by_cases ad : a = d
    · subst d; exact .inr ⟨(unique b a c mb ma mc bz cz (sg.2 _ _ e) (sg.2 _ _ f)).symm,rfl⟩
    by_cases bc : b = c
    · subst c; exact .inr ⟨rfl,(unique a b d ma mb md az dz e f).symm⟩
    by_cases bd : b = d
    · subst d; exact .inl ⟨(unique a b c ma mb mc az cz e (sg.2 _ _ f)).symm,rfl⟩
    exact False.elim (safe (four (a := a) (b := b) (c := c) (d := d) (by simp [*])
      (by intro i hi; simp at hi; grind) (by simp; grind) e f))
  · exact ⟨z,z,fun i j mi mj iz jz e => False.elim (ex ⟨i,j,mi,mj,iz,jz,e⟩)⟩

#print axioms typeIIFromBlocked
end A5
