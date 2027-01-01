import A5QuadrilateralMotif
import A5AppQuadSixCert
import A5AppQuadSevenCert
namespace A5.Quad
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
theorem lowSix (H:Host V)(G:Graph V)(sg:Simple G)(eq:H.all.length=6)
    (nr:¬Nonempty (Cycle G 6))(nb:¬Nonempty (Cycle (ComplementGraph G) 4)):
    ∃v,degOn G v H.all≤1:=by
  classical
  apply Classical.byContradiction;intro h
  let u:=entry H.all (Nat.le_of_eq eq.symm)
  have inj:=entryInj H.nd (Nat.le_of_eq eq.symm)
  let R:App.FQuadSix.P:=fun i j=>G (u i) (u j)
  let B:App.FQuadSix.P:=fun i j=>ComplementGraph G (u i) (u j)
  apply App.FQuadSix.impossible (R:=R) (B:=B)
  refine ⟨fun _ _=>sg.2 _ _,fun _ _=>(simpleComplement sg).2 _ _,?_,?_,App.ban4 _ nb u inj,?_⟩
  · intro i j ne;by_cases e:G (u i) (u j)
    · exact .inl e
    exact .inr ⟨fun w=>ne (inj _ _ w),e⟩
  · intro a b c d e f nn ha hb hc hd he hf
    exact nr (closeChain (a:=u a) (l:=[u b,u c,u d,u e,u f]) (mapDistinct inj nn) rfl (by decide) ⟨ha,hb,hc,hd,he,hf⟩)
  · intro i l nd sz m
    have sub:l.map u⊆neigh H (ComplementGraph G) (u i):=by
      intro t mt;obtain ⟨j,mj,rfl⟩:=List.mem_map.mp mt;exact memNeigh.mpr (m j mj)
    have bound:=size_le (mapDistinct inj nd) sub
    rw [List.length_map,sz,lenNeigh] at bound
    have sum:=complementaryDegrees G sg (u i) H.all H.nd
    simp only [if_pos (H.full _),eq] at sum
    exact h ⟨u i,by omega⟩
theorem lowSeven (H:Host V)(G:Graph V)(sg:Simple G)(eq:H.all.length=7)
    (nr:¬Nonempty (Cycle G 7))(nb:¬Nonempty (Cycle (ComplementGraph G) 4)):
    ∃v,degOn G v H.all≤1:=by
  classical
  apply Classical.byContradiction;intro h
  let u:=entry H.all (Nat.le_of_eq eq.symm)
  have inj:=entryInj H.nd (Nat.le_of_eq eq.symm)
  let R:App.FQuadSeven.P:=fun i j=>G (u i) (u j)
  let B:App.FQuadSeven.P:=fun i j=>ComplementGraph G (u i) (u j)
  apply App.FQuadSeven.impossible (R:=R) (B:=B)
  refine ⟨fun _ _=>sg.2 _ _,fun _ _=>(simpleComplement sg).2 _ _,?_,?_,App.ban4 _ nb u inj,?_⟩
  · intro i j ne;by_cases e:G (u i) (u j)
    · exact .inl e
    exact .inr ⟨fun w=>ne (inj _ _ w),e⟩
  · intro a b c d e f g nn ha hb hc hd he hf hg
    exact nr (closeChain (a:=u a) (l:=[u b,u c,u d,u e,u f,u g]) (mapDistinct inj nn) rfl (by decide) ⟨ha,hb,hc,hd,he,hf,hg⟩)
  · intro i l nd sz m
    have sub:l.map u⊆neigh H (ComplementGraph G) (u i):=by
      intro t mt;obtain ⟨j,mj,rfl⟩:=List.mem_map.mp mt;exact memNeigh.mpr (m j mj)
    have bound:=size_le (mapDistinct inj nd) sub
    rw [List.length_map,sz,lenNeigh] at bound
    have sum:=complementaryDegrees G sg (u i) H.all H.nd
    simp only [if_pos (H.full _),eq] at sum
    exact h ⟨u i,by omega⟩
theorem lowAll (H:Host V){G:Graph V}(sg:Simple G)(big:6≤H.all.length)
    (nr:¬Nonempty (Cycle G H.all.length))(nb:¬Nonempty (Cycle (ComplementGraph G) 4)):
    ∃v,degOn G v H.all≤1:=by
  by_cases six:H.all.length=6
  · exact lowSix H G sg six (six ▸ nr) nb
  by_cases seven:H.all.length=7
  · exact lowSeven H G sg seven (seven ▸ nr) nb
  exact lowCliqueVertex H sg (by omega) nr nb

theorem lowOfSafe (H:Host V){F R B:Graph V}{n:Nat}(big:6≤n)(eq:H.all.length=n)(s:Safe F R B n 4):
    ∃v,AtMostOne R v:=by
  have nb:¬Nonempty (Cycle (ComplementGraph R) 4):=by
    rintro ⟨c⟩;exact s.2.2.2.2.2 (weakenCycle c (fun a b e=>(s.2.2.1 a b e.1).resolve_left e.2))
  obtain ⟨v,h⟩:=lowAll H s.1 (by omega) (eq.symm ▸ s.2.2.2.2.1) nb
  exact ⟨v,(lowIff H R v).mp h⟩

theorem quadrilateralFeasible (H:Host V){F:Graph V}(sf:Simple F){n:Nat}(big:6≤n)(eq:H.all.length=n):
    (∃R B,Safe F R B n 4) ↔ MatchingPlusPath F:=by
  constructor
  · rintro ⟨R,B,s⟩;obtain ⟨v,h⟩:=lowOfSafe H big eq s;exact motifOfLeaf sf (leafOfLow s h)
  · intro m;obtain ⟨v,_,_⟩:=fresh (bans:=[]) H.nd (by simp;omega)
    exact safeOfLeaf H sf big eq (leafOfMotif v m)
#print axioms lowSix
#print axioms lowSeven
#print axioms lowAll
#print axioms lowOfSafe
#print axioms quadrilateralFeasible
end A5.Quad
