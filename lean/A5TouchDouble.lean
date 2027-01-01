import A5TwinTail
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V]
theorem omittedLength (C T : List V) (nc : C.Nodup) (nt : T.Nodup) (sub : T⊆C) :
    (C.filter (fun t => decide (t∉T))).length+T.length=C.length := by
  have le : (C.filter (fun t => decide (t∈T))).length=T.length := Nat.le_antisymm
    (size_le (nc.sublist List.filter_sublist) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2))
    (size_le nt (fun _ h => List.mem_filter.mpr ⟨sub h,by simp [h]⟩))
  have eq := cutLength C (fun t => decide (t∈T))
  have f : (fun t => !(decide (t∈T)))=(fun t => decide (t∉T)) := by funext t;simp
  rw [f,le] at eq;omega

/-- The touching case with exactly two red neighbours at y produces a
blue forbidden cycle via a seven-vertex segment and a universal tail. -/
theorem touchingDouble {R B : Graph V} {m : Nat} (h : DFrame R B m) {x y a b d e : V}
    (mx : x∈h.X) (my : y∈h.X) (xy : x≠y)
    (nd : [a,b,d].Nodup) (mem : [a,b,d]⊆h.c.s) (red : ∀ i,i∈[a,b,d] → R x i)
    (hit : R y (h.c.next a)) (me : e∈h.c.s) (re : R y e) (be : h.c.next a≠e)
    (only : ∀ t,t∈h.c.s → R y t → t=h.c.next a ∨ t=e) : False := by
  obtain ⟨q⟩ := adjacentInfo h mx my xy nd mem red hit
  let B0 := h.c.next a; let i := h.c.prev e
  have ma := mem (show a∈[a,b,d] by simp)
  have mb : B0∈h.c.s := h.c.inside _ ma
  have xa := red a (by simp)
  have mi : i∈h.c.s := (cyclePrev h.c e me).1
  have ine : h.c.next i=e := (cyclePrev h.c e me).2
  have ai : a≠i := fun eq => be ((congrArg h.c.next eq).trans ine)
  have nYa : ¬R y a := fun h1 => noConsecutiveExternal h.sr h.c (by have := h.hm;omega) h.no1 (h.off _ my) ma h1 hit
  have nYi : ¬R y i := fun h1 => noConsecutiveExternal h.sr h.c (by have := h.hm;omega) h.no1 (h.off _ my) mi h1 (ine.symm ▸ re)
  have allRed (z t : V) (mz : z∈h.X) (mt : t∈h.c.s) (r : R z t) : t∈q.Q := by
    by_cases zy : z=y
    · subst z; exact (q.union x mx xy t).mpr ⟨mt,.inl r⟩
    exact (q.union z mz zy t).mpr ⟨mt,.inr r⟩
  have iQ : i∉q.Q := by
    intro ii; have rx := ((q.union x mx xy i).mp ii).2.resolve_left nYi
    apply (noShiftJoin h.sr h.c (by have := h.hm;omega) h.no1 h.no2 (h.off _ mx) ma mi ai xa rx).2
      y (h.off _ my) xy hit
    rwa [ine]
  have inj (r s : V) (mr : r∈h.c.s) (ms : s∈h.c.s) (eq : h.c.next r=h.c.next s) : r=s :=
    (h.c.inv r mr).symm.trans ((congrArg h.c.prev eq).trans (h.c.inv s ms))
  have mb' := mem (show b∈[a,b,d] by simp); have md := mem (show d∈[a,b,d] by simp)
  obtain ⟨r,rm,ra,rn⟩ : ∃ r,r∈[a,b,d] ∧ r≠a ∧ h.c.next r≠i := by
    by_cases bo : h.c.next b=i
    · refine ⟨d,by simp,by simp at nd;grind,?_⟩
      exact fun eq => (by simp at nd;grind : b≠d) (inj b d mb' md (bo.trans eq.symm))
    exact ⟨b,by simp,by simp at nd;grind,bo⟩
  let j := h.c.next r
  have mr := mem rm; have rR := red r rm; have mj : j∈h.c.s := h.c.inside _ mr
  have jB : j≠B0 := fun eq => ra (inj r a mr ma eq)
  have je : j≠e := by
    intro eq
    have rI : r=i := (h.c.inv r mr).symm.trans (congrArg h.c.prev eq)
    exact iQ (rI ▸ allRed x r mx mr rR)
  have jQ : j∉q.Q := by
    intro jj; rcases ((q.union x mx xy j).mp jj).2 with yy|xx
    · exact (only j mj yy).elim jB je
    exact noConsecutiveExternal h.sr h.c (by have := h.hm;omega) h.no1 (h.off _ mx) mr rR xx
  let U := h.c.s.filter (fun t => decide (t∉q.Q))
  have mu (t : V) : t∈U ↔ t∈h.c.s ∧ t∉q.Q := by simp [U]
  have nu : U.Nodup := h.c.nd.sublist List.filter_sublist
  have lu : U.length=m := by
    have ll := omittedLength h.c.s q.Q h.c.nd q.nq q.old
    change U.length+q.Q.length=h.c.s.length at ll;rw [q.lq,h.c.len] at ll;omega
  have dis (w : V) (mw : w∈h.X) : w∉U := fun t => h.off w mw ((mu w).mp t).1
  have cross (w : V) (mw : w∈h.X) (t : V) (mt : t∈U) : B w t := by
    have p := (mu t).mp mt;exact (h.cover w t (fun e => dis w mw (e ▸ mt))).resolve_left (fun r => p.2 (allRed w t mw p.1 r))
  have ia : B i a := by
    have z := (shiftsPure h.sr h.cover h.c (by have := h.hm;omega) h.no1 h.no2 (h.off _ my) me mb (Ne.symm be) re hit).2.1
    change B i (h.c.prev (h.c.next a)) at z; rwa [h.c.inv a ma] at z
  have ay : B a y := h.sb.2 _ _ ((h.cover y a (fun e => h.off _ my (e ▸ ma))).resolve_left nYa)
  have jb : B j B0 := (shiftsPure h.sr h.cover h.c (by have := h.hm;omega) h.no1 h.no2 (h.off _ mx) mr ma ra rR xa).1.1
  obtain ⟨w,mw,wx⟩ := fresh (bans:=[x,y]) h.nx (by have := h.hm;simp [h.lx];omega)
  have ne : w≠x ∧ w≠y := by simpa using wx
  have bw : B B0 w := h.sb.2 _ _ ((h.cover w B0 (fun e => h.off _ mw (e ▸ mb))).resolve_left (q.majority w mw ne.2).2)
  have ab : a≠B0 := fun eq => h.sr.1 a (by have ed := h.c.edge a ma; change R a B0 at ed; rwa [←eq] at ed)
  have aQ := q.member.1; have bQ : B0∈q.Q := q.member.2
  have ib : i≠B0 := fun eq => iQ (eq.symm ▸ bQ)
  have aj : a≠j := fun eq => jQ (eq ▸ aQ)
  have sn : [i,a,j,B0].Nodup := by simp [Ne.symm ai,show i≠j from Ne.symm rn,ib,aj,ab,jB]
  apply h.ban
  apply twinTail h.sb h.nx nu h.lx lu dis cross (x:=x) (y:=y) (z:=w) (i:=i) (a:=a) (j:=j) (b:=B0)
    (by simp [xy,Ne.symm ne.1,Ne.symm ne.2]) (by intro t mt; simp at mt; grind) sn _ _ _
    (cross x mx i ((mu i).mpr ⟨mi,iQ⟩)) ia ay (cross y my j ((mu j).mpr ⟨mj,jQ⟩)) jb bw
  · intro t it ex; have mt : t∈h.c.s := by simp at it;rcases it with rfl|rfl|rfl|rfl <;> assumption
    exact h.off t ex mt
  · exact fun m => ((mu a).mp m).2 aQ
  exact fun m => ((mu B0).mp m).2 bQ
#print axioms touchingDouble
end A5
