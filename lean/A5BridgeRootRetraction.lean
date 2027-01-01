import A5BridgeRootStructure
namespace A5.BridgeTree
open Components
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
theorem anchorUnique {G:Graph V}(sg:Simple G){K Y:List V}(bs:Branches G K Y){x a b u v:V}
    (l:attachment G K Y x a u)(r:attachment G K Y x b v):a=b ∧ u=v:=
  bs.unique_attach _ _ _ _ l.1 r.1 l.2.1 r.2.1 l.2.2.1 r.2.2.1 ((l.2.2.2.flip (simpleOnSet sg Y)).concat r.2.2.2)
theorem coreRetract {G:Graph V}(sg:Simple G){S K Y:List V}(sp:Supported G S)(bs:Branches G K Y)
    (ys:∀t,t∈Y ↔ t∈S ∧ t∉K):
    ∃π:V→V,(∀x,x∈K → π x=x) ∧ ∀x y,G x y → (x∈K ∧ y∈K) ∨ π x=π y:=by
  classical
  let attached(x:V)(m:x∈Y):=Classical.choose (bs.exists_attach x m)
  let anchor(x:V)(m:x∈Y):=Classical.choose (Classical.choose_spec (bs.exists_attach x m))
  have info(x:V)(m:x∈Y):attachment G K Y x (attached x m) (anchor x m):=
    Classical.choose_spec (Classical.choose_spec (bs.exists_attach x m))
  let p(x:V):=if m:x∈Y then anchor x m else x
  have fix(x:V)(m:x∈K):p x=x:=by have no:x∉Y:=fun q=>((ys x).mp q).2 m;simp [p,no]
  have att {x u:V}(xy:x∈Y)(uk:u∈K)(xu:G x u):p x=u:=by
    have direct:attachment G K Y x x u:=⟨xy,uk,xu,.refl⟩
    simpa [p,xy] using (anchorUnique sg bs (info x xy) direct).2
  refine ⟨p,fix,?_⟩
  intro x y e;by_cases xk:x∈K <;> by_cases yk:y∈K
  · exact .inl ⟨xk,yk⟩
  · have yy:=(ys _).mpr ⟨(sp _ _ e).2,yk⟩
    exact .inr ((fix _ xk).trans (att yy xk (sg.2 _ _ e)).symm)
  · have xx:=(ys _).mpr ⟨(sp _ _ e).1,xk⟩
    exact .inr ((att xx yk e).trans (fix _ yk).symm)
  · have xx:=(ys _).mpr ⟨(sp _ _ e).1,xk⟩
    have yy:=(ys _).mpr ⟨(sp _ _ e).2,yk⟩
    obtain ⟨my,mv,g,w⟩:=info y yy
    have t:attachment G K Y x (attached y yy) (anchor y yy):=⟨my,mv,g,Walk.concat (.step .refl ⟨xx,yy,e⟩) w⟩
    exact .inr (by simpa [p,xx,yy] using (anchorUnique sg bs (info x xx) t).2)
theorem projectedStable {G:Graph V}{K:List V}{p:V→V}(fix:∀x,x∈K → p x=x)
    (collapse:∀x y,G x y → (x∈K ∧ y∈K) ∨ p x=p y){r x:V}(rK:r∈K)(xK:x∈K)(st:Stable G r x):
    Stable (OnSet G K) r x:=by
  intro a b;have w:=st a b
  have imp(i j:V)(e:dropEdge G a b i j):p i=p j ∨ dropEdge (OnSet G K) a b (p i) (p j):=by
    rcases collapse i j e.1 with ⟨m,n⟩|eq
    · exact .inr (by rw [fix i m,fix j n];exact ⟨⟨m,n,e.1⟩,e.2⟩)
    · exact .inl eq
  simpa only [fix _ rK,fix _ xK] using retractWalk p imp w

theorem coreRobust {G:Graph V}(sg:Simple G){r:V}{S K Y:List V}(sp:Supported G S)
    (bs:Branches G K Y)(rK:r∈K)(ks:∀x,x∈K → Stable G r x)(ys:∀t,t∈Y ↔ t∈S ∧ t∉K):
    ConnectedOn (OnSet G K) K ∧ ¬HasBridge (OnSet G K):=by
  obtain ⟨p,f,c⟩:=coreRetract sg sp bs ys
  have stable(x y:V)(xm:x∈K)(ym:y∈K):Stable (OnSet G K) x y:=by
    intro a b;have X:=projectedStable f c rK xm (ks x xm) a b;have Y:=projectedStable f c rK ym (ks y ym) a b
    exact (X.flip (simpleDrop (simpleOnSet sg K) a b)).concat Y
  constructor
  · apply (connectedIff (simpleOnSet sg K) _).mpr
    intro i j mi mj;exact Components.walkMap (fun _ _ e=>e.1) (stable i j mi mj r r)
  · rintro ⟨a,b,br⟩;have info:=(bridgeIff (simpleOnSet sg K) a b).mp br
    exact info.2 (stable a b info.1.1 info.1.2.1 a b)

theorem outsideUnstable {G:Graph V}(sg:Simple G){S K Y:List V}(sp:Supported G S)(bs:Branches G K Y)
    (ys:∀t,t∈Y ↔ t∈S ∧ t∉K){r x:V}(rK:r∈K)(mx:x∈Y):¬Stable G r x:=by
  obtain ⟨a,u,ay,uk,g,w⟩:=bs.exists_attach x mx
  let P(t:V):Prop:=t∈Y ∧ Walk (OnSet G Y) x t
  have travel {t:V}(path:Walk (dropEdge G a u) x t):P t:=by
    induction path with
    | refl=>exact ⟨mx,.refl⟩
    | @step i j h e ih=>
      by_cases jy:j∈Y
      · exact ⟨jy,.step ih.2 ⟨ih.1,jy,e.1⟩⟩
      have jk:j∈K:=Classical.byContradiction (fun nk=>jy ((ys _).mpr ⟨(sp _ _ e.1).2,nk⟩))
      have eq:=bs.unique_attach a i u j ay ih.1 uk jk g e.1 ((w.flip (simpleOnSet sg Y)).concat ih.2)
      exact False.elim (e.2 (.inl ⟨eq.1.symm,eq.2.symm⟩))
  intro st
  have root:=travel ((st a u).flip (simpleDrop sg a u))
  exact ((ys _).mp root.1).2 rK

theorem blockIff {G:Graph V}(sg:Simple G){S K Y:List V}(sp:Supported G S)(bs:Branches G K Y)
    (rob:ConnectedOn (OnSet G K) K ∧ ¬HasBridge (OnSet G K))(ys:∀t,t∈Y ↔ t∈S ∧ t∉K)
    (sub:K⊆S){r:V}(rK:r∈K)(x:V):x∈K ↔ x∈S ∧ Stable G r x:=by
  constructor
  · intro k;refine ⟨sub k,?_⟩
    intro a b;exact Components.walkMap (fun _ _ e=>⟨e.1.2.2,e.2⟩) (stableOfRobust (simpleOnSet sg K) rob.1 rob.2 rK k a b)
  · rintro ⟨m,s⟩;exact Classical.byContradiction (fun nk=>outsideUnstable sg sp bs ys rK ((ys _).mpr ⟨m,nk⟩) s)
#print axioms coreRobust
#print axioms outsideUnstable
#print axioms blockIff
end A5.BridgeTree
