import A5MatchingPigeonhole
namespace A5.Equality
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V] {F R B:Graph V} {k:Nat}
def mate (M:MatchingSlots F k)(x y:V):Prop:=∃i,Pair (M.left i) (M.right i) x y
theorem mateSymm (M:MatchingSlots F k){x y:V}(w:mate M x y):mate M y x:=by
  obtain ⟨i,e⟩:=w;exact ⟨i,e.elim (fun h=>.inr h.symm) (fun h=>.inl h.symm)⟩
theorem mateUnique (M:MatchingSlots F k){x y z:V}(a:mate M x y)(b:mate M x z):y=z:=by
  obtain ⟨i,ei⟩:=a;obtain ⟨j,ej⟩:=b
  have ii:endpoint M i x:=ei.elim (fun p=>.inl p.1) (fun p=>.inr p.1)
  have jj:endpoint M j x:=ej.elim (fun p=>.inl p.1) (fun p=>.inr p.1)
  have eq:=idxUnique M ii jj;subst j
  have ne:=M.dis i i;unfold Pair at ei ej;grind
theorem mateWild (M:MatchingSlots F k)(o:Old F R B){x y:V}(w:mate M x y):R x y ∧ B x y:=by
  obtain ⟨i,h⟩:=w;have p:=(o.2.2.2 _ _).mp (M.edge i)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p
  · exact ⟨o.1.2 _ _ p.1,o.2.1.2 _ _ p.2⟩
theorem hasRoot {q:Nat}{p:Split V q (k-1)}{M:MatchingSlots F k}(s:MSpread p M)
    {x:V}(mx:x∈p.x):∃u,u∈p.u ∧ mate M x u:=by
  obtain ⟨i,ne,e⟩:=s.covers _ mx;have xu:=(p.mem _).mp mx
  rcases s.oriented i ne with a|a
  · exact ⟨M.right i,a.2,i,.inl ⟨e.resolve_right (fun h=>xu (h ▸ a.2)),rfl⟩⟩
  · exact ⟨M.left i,a.2,i,.inr ⟨e.resolve_left (fun h=>xu (h ▸ a.2)),rfl⟩⟩
def redFirst {q:Nat}(p:Split V q (k-1))(M:MatchingSlots F k):Graph V:=fun x y=>x≠y ∧ ((x∈p.u ∧ y∈p.u) ∨ mate M x y)
def blueFirst {q:Nat}(p:Split V q (k-1))(M:MatchingSlots F k)(c:Fin k):Graph V:=
  fun x y=>x≠y ∧ (x∉p.u ∨ y∉p.u ∨ Pair (M.left c) (M.right c) x y)

theorem firstForm {q:Nat}(p:Split V q (k-1))(hk:1≤k)(M:MatchingSlots F k)(o:Old F R B)
    (one:Components.oneCross p R)(typ:TypeI R B p):
    ∃s:MSpread p M,R=redFirst p M ∧ B=blueFirst p M s.core:=by
  classical
  obtain ⟨s⟩:=firstSpread p hk M o typ
  let c:=s.core
  have neR {x y:V}(h:R x y):x≠y:=fun e=>o.1.1 _ (e ▸ h)
  have neB {x y:V}(h:B x y):x≠y:=fun e=>o.2.1.1 _ (e ▸ h)
  have fc:mate M (M.left c) (M.right c):=⟨c,.inl ⟨rfl,rfl⟩⟩
  have ic (x y:V)(xu:x∈p.u)(yu:y∈p.u)(b:B x y):Pair (M.left c) (M.right c) x y:=by
    obtain ⟨a,b',rule⟩:=typ.1
    have h:=rule _ _ xu yu b;have j:=rule _ _ s.coreIn.1 s.coreIn.2 (mateWild M o fc).2
    change Pair a b' (M.left c) (M.right c) at j
    unfold Pair at h j ⊢;grind
  have redU (x y:V)(xu:x∈p.u)(yu:y∈p.u)(ne:x≠y):R x y:=by
    rcases o.2.2.1 x y ne with r|b
    · exact r
    · exact (mateWild M o ⟨c,ic _ _ xu yu b⟩).1
  have cross (x i:V)(mx:x∈p.x)(mi:i∈p.u)(e:R x i):mate M x i:=by
    obtain ⟨j,mj,hj⟩:=hasRoot s mx
    have eq:=one x mx i j mi mj e (mateWild M o hj).1
    exact eq ▸ hj
  have out (x y:V)(mx:x∈p.x)(my:y∈p.x):¬R x y:=by
    intro e
    obtain ⟨i,mi,hi⟩:=hasRoot s mx;obtain ⟨j,mj,hj⟩:=hasRoot s my
    have eq:=typ.2 x y i j mx my mi mj (mateWild M o hi).1 (mateWild M o hj).1 (.step .refl ⟨mx,my,e⟩)
    subst j
    exact neR e (mateUnique M (mateSymm M hi) (mateSymm M hj))
  have rform (x y:V):R x y ↔ redFirst p M x y:=by
    constructor
    · intro e;refine ⟨neR e,?_⟩
      by_cases xu:x∈p.u <;> by_cases yu:y∈p.u
      · exact .inl ⟨xu,yu⟩
      · exact .inr (mateSymm M (cross _ _ ((p.mem _).mpr yu) xu (o.1.2 _ _ e)))
      · exact .inr (cross _ _ ((p.mem _).mpr xu) yu e)
      · exact False.elim (out _ _ ((p.mem _).mpr xu) ((p.mem _).mpr yu) e)
    · rintro ⟨n,h|h⟩;exact redU _ _ h.1 h.2 n;exact (mateWild M o h).1
  refine ⟨s,funext (fun x=>funext (fun y=>propext (rform x y))),?_⟩
  funext x y;apply propext
  constructor
  · intro b;refine ⟨neB b,?_⟩
    by_cases xu:x∈p.u <;> by_cases yu:y∈p.u
    · exact .inr (.inr (ic _ _ xu yu b))
    · exact .inr (.inl yu)
    all_goals exact .inl xu
  · rintro ⟨ne,h⟩
    rcases o.2.2.1 x y ne with r|b
    · rcases (rform _ _).mp r with ⟨_,inner|m⟩
      · exact (mateWild M o ⟨c,(h.resolve_left (not_not_intro inner.1)).resolve_left (not_not_intro inner.2)⟩).2
      · exact (mateWild M o m).2
    · exact b
#print axioms hasRoot
#print axioms firstForm
end A5.Equality
