import A5RankBridgeCount
namespace A5.Components
variable {V:Type}
def RobustCuts (G:Graph V)(u:List V):Prop:=∀(p:V→Bool)(i j:V),i∈u→j∈u→p i≠p j→∀a b,a∈u→b∈u→∃x y,G x y ∧ p x≠p y ∧ ¬Pair a b x y
theorem sameColour{G:Graph V}(p:V→Bool)(inv:∀x y,G x y→p x=p y){a b:V}(path:Walk G a b):p a=p b:=by
  induction path with|refl=>rfl|step _ e ih=>exact ih.trans (inv _ _ e)
theorem robustCutIff{G:Graph V}(sg:Simple G){u:List V}(sp:Supported G u):ConnectedOn G u ∧ ¬HasBridge G ↔ RobustCuts G u:=by
  classical
  constructor
  · rintro ⟨co,no⟩ p i j mi mj sep a b _ _
    apply Classical.byContradiction;intro none
    have inv(x y:V)(e:dropEdge G a b x y):p x=p y:=by apply Classical.byContradiction;intro h;exact none ⟨x,y,e.1,h,e.2⟩
    have edle(x y:V)(e:G x y):p x=p y:=by
      by_cases t:Pair a b x y
      · have ab:G a b:=by rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact e;exact sg.2 _ _ e
        have pp:p a=p b:=by
          apply Classical.byContradiction;intro d;apply no;refine ⟨a,b,(bridgeIff sg a b).mpr ⟨ab,fun w=>d (sameColour p inv w)⟩⟩
        rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact pp;exact pp.symm
      · exact inv _ _ ⟨e,t⟩
    exact sep (sameColour p edle ((connectedIff sg _).mp co i j mi mj))
  · intro cuts;constructor
    · intro f iv i j mi mj;apply Classical.byContradiction;intro ne
      let p:=fun x=>decide (f x=f i)
      obtain ⟨x,y,e,h,_⟩:=cuts p i j mi mj (by simp [p,Ne.symm ne]) i i mi mi
      exact h (by simp [p,iv x y e])
    · rintro ⟨a,b,ab,f,inv,ne⟩;let p:=fun x=>decide (f x=f a)
      obtain ⟨ma,mb⟩:=sp a b ab
      obtain ⟨x,y,e,h,other⟩:=cuts p a b ma mb (by simp [p,Ne.symm ne]) a b ma mb
      exact h (by simp [p,inv x y ⟨e,other⟩])
#print axioms robustCutIff
end A5.Components
