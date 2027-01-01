import A5AppendixOddConstruction
namespace A5.AppOdd
set_option grind.warning false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {V:Type} [DecidableEq V]
theorem sideUpper {k : Nat} (p : Split V (k-1) (k-1)) (hk : 4 ≤ k) (z : V)
    {B : Graph V} {r b : List V} (nd : (r ++ b).Nodup)
    (hb : ¬ Nonempty (Cycle (adjoin B b) k))
    (red : ∀ i j, i ∈ r → j ∈ r → i ∈ p.u → j ∈ p.x → False)
    (blue : ∀ i j, (i ∈ p.u ↔ j ∈ p.u) → i ≠ j → Forbidden B k i j) :
    (r ++ b).length ≤ k := by
  by_cases h : ∃ i, i ∈ r ∧ i ∈ p.u
  · obtain ⟨i,hi,iu⟩ := h
    obtain ⟨a,ha⟩ := pick (P := fun j => j ∈ b ∧ j ∉ p.u) z (fun _ _ hj hl ne =>
      avoid hb hj.1 hl.1 (blue _ _ (iff_of_false hj.2 hl.2) ne))
    have sub : r ++ b ⊆ a :: p.u := by
      intro j hj
      by_cases ju : j ∈ p.u
      · exact List.mem_cons_of_mem _ ju
      rcases List.mem_append.mp hj with jr|jb
      · exact False.elim (red _ _ hi jr iu ((p.mem _).mpr ju))
      exact List.mem_cons.mpr (.inl (ha j ⟨jb,ju⟩))
    have := size_le nd sub
    rw [List.length_cons,p.lu] at this;omega
  · obtain ⟨a,ha⟩ := pick (P := fun j => j ∈ b ∧ j ∈ p.u) z (fun _ _ hj hl ne =>
      avoid hb hj.1 hl.1 (blue _ _ (iff_of_true hj.2 hl.2) ne))
    have sub : r ++ b ⊆ a :: p.x := by
      intro j hj
      by_cases ju : j ∈ p.u
      · rcases List.mem_append.mp hj with jr|jb
        · exact False.elim (h ⟨j,jr,ju⟩)
        exact List.mem_cons.mpr (.inl (ha j ⟨jb,ju⟩))
      exact List.mem_cons_of_mem _ ((p.mem _).mpr ju)
    have := size_le nd sub
    rw [List.length_cons,p.lx] at this;omega


theorem crossLarge {F R B : Graph V} {k n : Nat} (o : Old F R B) (t : Balanced B R k)
    (odd : n%2 = 1) (hn : 5 ≤ n) (hi : n ≤ k)
    {a b : V} (ha : a ∈ t.p.u) (hb : b ∈ t.p.x) : Forbidden R n a b := by
  have ux := fun i => (t.p.mem i).mp
  have red : ∀ i j, i ∈ t.p.u → j ∈ t.p.x → (i ≠ t.c ∨ j ≠ t.d) → R i j := by
    intro i j iu jx h
    have ne : i ≠ j := by rintro rfl; exact ux _ jx iu
    exact (o.2.2.1 _ _ ne).resolve_right (fun e => by have := t.cross i j iu jx e; grind)
  have gap : Gaps R t.p.u t.p.x 1 := by
    intro i j ix jx _
    refine ⟨[t.c],by simp,?_⟩
    intro z zu nz
    simp at nz
    exact ⟨o.1.2 _ _ (red _ _ zu ix (.inl nz)),red _ _ zu jx (.inl nz)⟩
  have lx := t.p.lx
  have lu := t.p.lu
  obtain ⟨x,hx,avoid⟩ := fresh (bans := [b,t.d]) t.p.nx (by simp; omega)
  simp at avoid
  obtain ⟨l,nl,ll,sl⟩ := interiors t.p.nx hx hb avoid.1
  let xs := l.take (n/2-2)
  have len : xs.length = n/2-2 := by simp [xs,Nat.min_eq_left (by omega : n/2-2 ≤ l.length)]
  have sub : (x::b::xs) ⊆ t.p.x := by
    intro i im
    apply sl
    simp only [List.mem_cons] at *
    exact im.imp_right fun h => h.imp_right fun m => List.mem_of_mem_take m
  have nx : (x::b::xs).Nodup := nl.sublist
    ((List.take_sublist _ _).cons₂ b |>.cons₂ x)
  obtain ⟨w,hw,nw,lw,sw⟩ := weave gap t.p.nu ux nx sub [a] (by simp; omega)
  have ax := ux x hx
  have ab := ux b hb
  have skip : ∀ i, i ∈ w → i ≠ a ∧ i ≠ b ∧ i ≠ x := by
    intro i im
    rcases sw i im with h|⟨h,h'⟩
    · have := ux i (sub (by simp [h]))
      simp at nx; grind
    simp at h'; grind
  have nd : (a::b::x::w).Nodup := by simp [nw]; grind
  exact closeStar nd (by simp; omega) (by simp) (by simp) ⟨red _ _ ha hx (.inr avoid.2),hw⟩

theorem cliqueForbidden {F R B:Graph V} {n:Nat} (hn:4≤n) (o:Old F R B) (t:Balanced B R n) :
    ∀i j,(i∈t.p.u ↔ j∈t.p.u) → i≠j → Forbidden B n i j :=by
  have clique : ∀ u : List V, u.Nodup → u.length = n-1 →
      (∀ i j, i ∈ u → j ∈ u → (i ∈ t.p.u ↔ j ∈ t.p.u)) →
      ∀ i j, i ∈ u → j ∈ u → i ≠ j → Forbidden B n i j := by
    intro u nd len same i j im jm ne
    apply denseForbidden nd (by omega) _ im jm ne
    refine ⟨[],by simp; omega,?_⟩
    intro x y xm ym xy no
    exact False.elim (t.pure x y (same x y xm ym) ((o.2.2.1 _ _ xy).resolve_right no))
  intro i j iff' ne
  by_cases m : i ∈ t.p.u
  · exact clique t.p.u t.p.nu t.p.lu (by intros; grind) i j m (iff'.mp m) ne
  have d := fun x => (t.p.mem x).mp
  exact clique t.p.x t.p.nx t.p.lx (by intros; grind) i j
    ((t.p.mem _).mpr m) ((t.p.mem _).mpr (by grind)) ne

theorem shapeUpper {F R B:Graph V} {n s:Nat} (hn:4≤n) (hs:3≤s) (le:s≤n) (odd:s%2=1)
    (o:Old F R B) (t:Balanced B R n) {r b:List V} (nd:(r++b).Nodup)
    (hr:¬Nonempty (Cycle (adjoin R r) s)) (hb:¬Nonempty (Cycle (adjoin B b) n)) :
    (r++b).length≤n :=by
  have inner:=cliqueForbidden hn o t
  by_cases many:5≤s
  · exact sideUpper t.p hn t.c nd hb (fun _ _ ir jr iu jx=>avoid hr ir jr (crossLarge o t odd many le iu jx)) inner
  have seq:s=3:=by omega
  subst s
  by_cases both:∃i j,i∈r ∧ j∈r ∧ i∈t.p.u ∧ j∈t.p.x
  · obtain ⟨i,j,ir,jr,iu,jx⟩:=both
    have miss (a b:V) (ar:a∈r) (br:b∈r) (au:a∈t.p.u) (bx:b∈t.p.x) : a=t.c ∧ b=t.d:=by
      have ne:a≠b:=by rintro rfl;exact (t.p.mem a).mp bx au
      apply t.cross a b au bx
      apply (o.2.2.1 a b ne).resolve_left
      intro edge
      exact hr (closeStar (l:=[]) (by simp [ne]) (by simp) ar br edge)
    obtain ⟨a,ua⟩:=pick (P:=fun v=>v∈b ∧ v∈t.p.u) t.c (fun _ _ a b ne=>avoid hb a.1 b.1 (inner _ _ (iff_of_true a.2 b.2) ne))
    obtain ⟨q,uq⟩:=pick (P:=fun v=>v∈b ∧ v∉t.p.u) t.c (fun _ _ a b ne=>avoid hb a.1 b.1 (inner _ _ (iff_of_false a.2 b.2) ne))
    have sub:r++b ⊆ [t.c,t.d,a,q] :=by
      intro z h
      rcases List.mem_append.mp h with zr|zb
      · by_cases zu:z∈t.p.u
        · simp [(miss z j zr jr zu jx).1]
        · simp [(miss i z ir zr iu ((t.p.mem z).mpr zu)).2]
      · by_cases zu:z∈t.p.u
        · simp [ua z ⟨zb,zu⟩]
        · simp [uq z ⟨zb,zu⟩]
    have zle:=size_le nd sub
    simp only [List.length_cons,List.length_nil] at zle
    omega
  exact sideUpper t.p hn t.c nd hb (fun i j ir jr iu jx=>both ⟨i,j,ir,jr,iu,jx⟩) inner

theorem oddPairDegreeUpper (H:Host V) {F:Graph V} {n s d:Nat} (hn:4≤n) (hs:3≤s) (le:s≤n)
    (odd:s%2=1) (order:H.all.length=2*n-2) (atn:Attains F n s d) : d≤n:=by
  obtain ⟨R,B,r,b,sr,sb,c,w,nd,len,nr,nb⟩:=atn
  have safe:Safe F R B n s:=⟨sr,sb,c,w,
    fun ⟨cy⟩=>nr (mapSimpleCycle some (fun _ _ h=>Option.some.inj h) (fun _ _ e=>e) (by omega) cy),
    fun ⟨cy⟩=>nb (mapSimpleCycle some (fun _ _ h=>Option.some.inj h) (fun _ _ e=>e) hs cy)⟩
  rcases oddPairShape H hn hs le order safe with a|⟨eq,a⟩
  · have h:=List.pairwise_append.mp nd
    have nd':(b++r).Nodup:=List.pairwise_append.mpr ⟨h.2.1,h.1,fun x hx y hy=>Ne.symm (h.2.2 y hy x hx)⟩
    have z:=shapeUpper hn hs le odd (F:=F) (R:=B) (B:=R)
      ⟨sb,sr,fun i j ne=>(c i j ne).symm,fun i j=>(w i j).trans and_comm⟩ (Classical.choice a) nd' nb nr
    simp only [List.length_append] at len z;omega
  · subst s
    exact len ▸ shapeUpper hn hs (Nat.le_refl n) odd ⟨sr,sb,c,w⟩ (Classical.choice a) nd nr nb

theorem oddPairMaximum (H:Host V) {F:Graph V} (sf:Simple F) {n s:Nat} (hn:4≤n) (hs:3≤s)
    (le:s≤n) (odd:s%2=1) (order:H.all.length=2*n-2) (h:Single F) : Maximum F n s n :=
  ⟨oddPairAttains H sf hn odd order h,fun _ a=>oddPairDegreeUpper H hn hs le odd order a⟩

theorem oddOrdinaryOrder {n s:Nat} (hn:4≤n) (hs:3≤s) (le:s≤n) (odd:s%2=1):
    OrdinaryCritical n s (2*n-2) :=by
  let H:=finiteHost (2*n-2)
  have eq:H.all.length=2*n-2:=List.length_finRange
  have f:Simple (fun (_ _:Fin (2*n-2))=>False):=⟨fun _=>id,fun _ _=>id⟩
  have v:Fin (2*n-2):=⟨0,by omega⟩
  apply ordinaryCriticalOfStar (by omega) hs (d:=n) (by omega)
  exact oddPairMaximum H f hn hs le odd eq ⟨v,v,fun _ _ h=>False.elim h⟩
#print axioms crossLarge
#print axioms cliqueForbidden
#print axioms shapeUpper
#print axioms oddPairDegreeUpper
#print axioms oddPairMaximum
#print axioms oddOrdinaryOrder
end A5.AppOdd
