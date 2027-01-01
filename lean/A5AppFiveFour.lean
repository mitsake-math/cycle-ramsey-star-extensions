import A5SmallBalanced
import A5AppWedgeCert
import A5AppTwoPairsCert
import A5CycleAverages
namespace A5.App
set_option grind.warning false
variable {V:Type} [DecidableEq V]
def fill (H:Host V) (l:List V):List V:=l++H.all.filter (fun i=>decide (i∉l))
theorem fillNodup (H:Host V) {l:List V} (nd:l.Nodup):(fill H l).Nodup:=by
  refine List.pairwise_append.mpr ⟨nd,H.nd.sublist List.filter_sublist,?_⟩
  intro i mi j mj eq
  exact of_decide_eq_true (List.mem_filter.mp mj).2 (eq ▸ mi)
theorem fillLen (H:Host V) {l:List V} (nd:l.Nodup):(fill H l).length=H.all.length:=by
  apply Nat.le_antisymm (size_le (fillNodup H nd) (fun t _=>H.full t))
  apply size_le H.nd;intro t _;by_cases m:t∈l
  · exact List.mem_append_left _ m
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨H.full t,by simpa⟩)
omit [DecidableEq V] in
theorem ban5 {k:Nat} (G:Graph V) (no:¬Nonempty (Cycle G 5)) (u:Fin k→V) (inj:∀i j,u i=u j → i=j):
    ∀a b c d e,[a,b,c,d,e].Nodup → G (u a) (u b) → G (u b) (u c) → G (u c) (u d) → G (u d) (u e) → G (u e) (u a) → False:=by
  intro a b c d e nd ab bc cd de ea;classical
  exact no (closeChain (a:=u a) (l:=[u b,u c,u d,u e]) (mapDistinct inj nd) rfl (by decide) ⟨ab,bc,cd,de,ea⟩)
theorem forbidWedge (H:Host V) (cap:6≤H.all.length) {F R B:Graph V} (safe:Safe F R B 5 4)
    {a b c:V} (nd:[a,b,c].Nodup) (ab:F a b) (ac:F a c):False:=by
  obtain ⟨sr,sb,co,wi,nr,nb⟩:=safe
  let ls:=fill H [a,b,c];have len:6≤ls.length:=by simpa [ls,fillLen H nd] using cap
  let u:=entry ls len;have inj:=entryInj (fillNodup H nd) len
  let R': FWedge.P:=fun i j=>R (u i) (u j);let B': FWedge.P:=fun i j=>B (u i) (u j)
  have bad:FWedge.Bad R' B':=⟨fun _ _=>sr.2 _ _,fun _ _=>sb.2 _ _,fun i j n=>co _ _ (fun e=>n (inj _ _ e)),ban5 R nr u inj,ban4 B nb u inj⟩
  exact FWedge.impossible bad ((wi a b).mp ab).1 ((wi a c).mp ac).1 ((wi a b).mp ab).2 ((wi a c).mp ac).2
theorem forbidTwoPairs (H:Host V) (cap:6≤H.all.length) {F R B:Graph V} (safe:Safe F R B 5 4)
    {a b c d:V} (nd:[a,b,c,d].Nodup) (ab:F a b) (cd:F c d):False:=by
  obtain ⟨sr,sb,co,wi,nr,nb⟩:=safe
  let ls:=fill H [a,b,c,d];have len:6≤ls.length:=by simpa [ls,fillLen H nd] using cap
  let u:=entry ls len;have inj:=entryInj (fillNodup H nd) len
  let R': FTwoPairs.P:=fun i j=>R (u i) (u j);let B': FTwoPairs.P:=fun i j=>B (u i) (u j)
  have bad:FTwoPairs.Bad R' B':=⟨fun _ _=>sr.2 _ _,fun _ _=>sb.2 _ _,fun i j n=>co _ _ (fun e=>n (inj _ _ e)),ban5 R nr u inj,ban4 B nb u inj⟩
  exact FTwoPairs.impossible bad ((wi a b).mp ab).1 ((wi c d).mp cd).1 ((wi a b).mp ab).2 ((wi c d).mp cd).2
theorem onlySingleFiveFour (H:Host V) (cap:6≤H.all.length) {F R B:Graph V} (sf:Simple F) (safe:Safe F R B 5 4):Single F:=by
  classical
  by_cases non:∃a b,F a b
  · obtain ⟨a,b,ab⟩:=non;refine ⟨a,b,?_⟩
    intro x y xy;have ne:a≠b:=fun e=>sf.1 b (e ▸ ab);have ne':x≠y:=fun e=>sf.1 y (e ▸ xy)
    have star (i j t:V) (h:F i j) (g:F i t):j=t:=by
      apply Classical.byContradiction;intro neq
      apply forbidWedge H cap safe _ h g
      have ij:i≠j:=fun e=>sf.1 _ (e ▸ h);have it:i≠t:=fun e=>sf.1 _ (e ▸ g);simp [ij,it,neq]
    by_cases xa:x=a
    · subst x;exact .inl ⟨rfl,star a y b xy ab⟩
    by_cases xb:x=b
    · subst x;exact .inr ⟨rfl,star b y a xy (sf.2 _ _ ab)⟩
    by_cases ya:y=a
    · subst y;exact .inr ⟨star a x b (sf.2 _ _ xy) ab,rfl⟩
    by_cases yb:y=b
    · subst y;exact .inl ⟨star b x a (sf.2 _ _ xy) (sf.2 _ _ ab),rfl⟩
    apply False.elim;apply forbidTwoPairs H cap safe _ ab xy
    simp [ne,ne',Ne.symm xa,Ne.symm xb,Ne.symm ya,Ne.symm yb]
  · obtain ⟨v,_⟩:=List.exists_mem_of_length_pos (l:=H.all) (by omega)
    exact ⟨v,v,fun x y e=>(non ⟨x,y,e⟩).elim⟩
theorem fiveFourFeasible (H:Host V) {F:Graph V} (sf:Simple F) (o:H.all.length=6):
    (Feasible F 5 2 ↔ Single F) ∧ (Single F → Attains F 5 4 4):=by
  have lower (s:Single F):Attains F 5 4 4:=by
    obtain ⟨p,a,b,m,n,w⟩:=singleSplitSmall H sf (k:=2) (by decide) o s
    exact balancedStarSmall sf (by decide) (by decide) p a b m n w
  exact ⟨⟨fun ⟨_,_,s⟩=>onlySingleFiveFour H (by omega) sf s,fun s=>forgetStar (by decide) (by decide) (lower s)⟩,lower⟩
#print axioms fiveFourFeasible
end A5.App

