import A5TouchSecond
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V]
/-- In the adjacent large-neighbourhood branch, a singleton second
neighbourhood gives two possible blue edge faults and a blue partition. -/
theorem touchingSingleton {R B : Graph V} {m : Nat} (h : DFrame R B m) (H : Host V)
    (ord : H.all.length=3*m+1) {x y a b d : V} (mx : x∈h.X) (my : y∈h.X) (xy : x≠y)
    (nd : [a,b,d].Nodup) (mem : [a,b,d]⊆h.c.s) (red : ∀ i,i∈[a,b,d] → R x i)
    (hit : R y (h.c.next a)) (only : ∀ t,t∈h.c.s → R y t → t=h.c.next a) :
    Nonempty (RawLarge B (2*m+2) (m+1)) := by
  obtain ⟨r⟩ := adjacentInfo h mx my xy nd mem red hit
  let p := h.c.next a
  let T := r.Q.erase p
  have tr (t : V) : t∈T ↔ t≠p ∧ t∈r.Q := r.nq.mem_erase_iff
  have nt : T.Nodup := r.nq.erase _
  have st : T⊆h.c.s := fun t m => r.old ((tr t).mp m).2
  have lt : T.length=m := by have lp := List.length_erase_of_mem r.member.2; change (r.Q.erase p).length=m; rw [lp,r.lq];omega
  have same (z : V) (mz : z∈h.X) (zy : z≠y) (t : V) (mt : t∈h.c.s) : t∈T ↔ R z t := by
    constructor
    · intro te
      obtain ⟨tp,tq⟩ := (tr t).mp te
      exact ((r.union z mz zy t).mp tq).2.resolve_left (fun yy => tp (only t mt yy))
    intro zz
    have tp : t≠p := fun eq => (r.majority z mz zy).2 (by change R z p; rwa [←eq])
    exact (tr t).mpr ⟨tp,(r.union z mz zy t).mpr ⟨mt,.inr zz⟩⟩
  have ind (t : V) (mt : t∈T) : h.c.next t∉T := fun n =>
    noConsecutiveExternal h.sr h.c (by have := h.hm;omega) h.no1 (h.off _ mx) (st mt)
      ((same x mx xy t (st mt)).mp mt) ((same x mx xy _ (st n)).mp n)
  have together (i j : V) (mi : i∈T) (mj : j∈T) (_ : i≠j) : ∃ z,z∈h.X ∧ R z i ∧ R z j :=
    ⟨x,mx,(same x mx xy _ (st mi)).mp mi,(same x mx xy _ (st mj)).mp mj⟩
  obtain ⟨t,mt,tt⟩ := twoApartMax h.c h.hm nt st lt ind
  obtain ⟨u,v,mu,mv,_,lw,fault⟩ := blueCoreOneFault h T nt st lt ind together
  let W := h.c.s.filter (fun t => decide (t∉T))
  have mw (i : V) : i∈W ↔ i∈h.c.s ∧ i∉T := by simp [W]
  have nw : W.Nodup := h.c.nd.sublist List.filter_sublist
  have dis (i : V) (mi : i∈h.X) : i∉W := fun m => h.off i mi ((mw i).mp m).1
  have near (z : V) (mz : z∈h.X) (zy : z≠y) : ¬R z y :=
    noExternalJoin h.sr h.c (by have := h.hm;omega) h.no1 h.no2 (mem (by simp)) (h.off _ mz) (h.off _ my)
      (r.majority z mz zy).1 (d:=1) (.inl rfl) hit
  have clique : IsCliqueOn B h.X := by
    intro i j mi mj ne
    apply (h.cover _ _ ne).resolve_left
    by_cases iy : i=y
    · subst i; exact fun e => near j mj (Ne.symm ne) (h.sr.2 _ _ e)
    by_cases jy : j=y
    · subst j; exact near i mi iy
    exact noExternalJoin h.sr h.c (by have := h.hm;omega) h.no1 h.no2 (st mt) (h.off _ mi) (h.off _ mj)
      ((same i mi iy _ (st mt)).mp mt) (d:=2) (.inr rfl) ((same j mj jy _ (st tt)).mp tt)
  have cross (i j : V) (mi : i∈h.X) (mj : j∈W) (ng : ¬B i j) : i=y ∧ j=p := by
    have mj' := (mw j).mp mj
    have rr := (h.cover i j (fun e => dis i mi (e ▸ mj))).resolve_right ng
    by_cases iy : i=y
    · exact ⟨iy,only j mj'.1 (iy ▸ rr)⟩
    exact False.elim (mj'.2 ((same i mi iy j mj'.1).mpr rr))
  have nu : (W++h.X).Nodup := List.pairwise_append.mpr ⟨nw,h.nx,fun i mi j mj eq => dis j mj (eq ▸ mi)⟩
  have ls : W.length=m+1 := lw
  have len : (W++h.X).length=2*m+1 := by simp [h.lx,ls];omega
  have dense : Dense B (W++h.X) := by
    refine ⟨[(u,v),(y,p)],by have := h.hm; simp [len]; omega,?_⟩
    intro i j mi mj ij miss
    rcases List.mem_append.mp mi with mi|mi <;> rcases List.mem_append.mp mj with mj|mj
    · exact ⟨(u,v),by simp,fault i j mi mj ij miss⟩
    · have cr := cross j i mj mi (fun e => miss (h.sb.2 _ _ e)); exact ⟨(y,p),by simp,.inr ⟨cr.2,cr.1⟩⟩
    · have cr := cross i j mi mj miss; exact ⟨(y,p),by simp,.inl cr⟩
    exact False.elim (miss (clique i j mi mj ij))
  apply rawFromSpans H (n:=2*m+2) (k:=m+1) h.sb (by have := h.hm;omega) (by omega) (W++h.X) nu (by omega) _ h.ban
  intro i j mi mj ij; exact denseSpans nu dense mi mj ij
#print axioms touchingSingleton
end A5
