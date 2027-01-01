import A5Motifs
namespace A5.Components
variable {V:Type} [DecidableEq V]
def keys(K:Kind)(a b c d:V):List V:=match K with|.path=>[a,b,d]|.matching=>[a,b,c,d]
omit [DecidableEq V] in
theorem frameKeys{K:Kind}{a b c d:V}(f:Frame K a b c d):
    (keys K a b c d).Nodup ∧ (keys K a b c d).length=K.width ∧ ∀x,x∈keys K a b c d ↔ Names a b c d x:=by
  cases K with
  | path=>obtain ⟨ab,cd,_,ad,eq⟩:=f;change b=c at eq;subst c;simp [keys,Kind.width,Names,ab,ad,cd]
  | matching=>obtain ⟨ab,cd,ac,ad,bc,bd⟩:=f;simp [keys,Kind.width,Names,ab,cd,ac,ad,bc,bd]
omit [DecidableEq V] in
theorem slotFrame(K:Kind){G:Graph V}(sg:Simple G)(k:Nat):SlotKind K G k ↔ ∃a b c d,Frame K a b c d ∧ CoreTwo G k a b c d:=by
  cases K with
  | path=>
    constructor
    · rintro ⟨a,b,d,ad,q⟩
      have keep:=q;obtain ⟨_,_,_,_,_,_,_,ab,bd,_⟩:=keep
      have h:a≠b:=fun z=>sg.1 _ (z ▸ ab);exact ⟨a,b,b,d,⟨h,fun z=>sg.1 _ (z ▸ bd),h,ad,rfl⟩,q⟩
    · rintro ⟨a,b,c,d,⟨_,_,_,ad,eq⟩,q⟩;change b=c at eq;subst c;exact ⟨a,b,d,ad,q⟩
  | matching=>
    constructor
    · rintro ⟨a,b,c,d,ac,ad,bc,bd,q⟩;have keep:=q;obtain ⟨_,_,_,_,_,_,_,ab,cd,_⟩:=keep
      exact ⟨a,b,c,d,⟨fun z=>sg.1 _ (z ▸ ab),fun z=>sg.1 _ (z ▸ cd),ac,ad,bc,bd⟩,q⟩
    · rintro ⟨a,b,c,d,⟨_,_,ac,ad,bc,bd⟩,q⟩;exact ⟨a,b,c,d,ac,ad,bc,bd,q⟩
def BlockEdges(G:Graph V)(S:List V)(a b c d:V):Prop:=G a b ∧ G c d ∧ ConnectedOn G S ∧
  ∀x y,G x y→Pair a b x y ∨ Pair c d x y ∨ (x∈S ∧ y∈S)
omit [DecidableEq V] in
theorem blockEdgesMove{G:Graph V}{S R:List V}{a b c d:V}(eq:∀x,x∈S ↔ x∈R)(h:BlockEdges G S a b c d):BlockEdges G R a b c d:=by
  refine ⟨h.1,h.2.1,fun f inv x y xm ym=>h.2.2.1 f inv x y ((eq x).mpr xm) ((eq y).mpr ym),?_⟩
  intro x y e;rcases h.2.2.2 x y e with p|p|p;exact .inl p;exact .inr (.inl p);exact .inr (.inr ⟨(eq x).mp p.1,(eq y).mp p.2⟩)
theorem motifDescribe(K:Kind){G:Graph V}{S T:List V}(nd:T.Nodup)(width:T.length=K.width)(off:∀x,x∈S→x∉T):
  OuterPiece (Model K) G S T ↔ Simple G ∧ ∃a b c d,Frame K a b c d ∧
    (∀x,x∈T ↔ Names a b c d x) ∧ BlockEdges G S a b c d:=by
  constructor
  · rintro ⟨sg,split,co,p⟩
    obtain ⟨a,b,c,d,fr,mem,ed⟩:=(framesModel K nd width).mp p
    refine ⟨sg,a,b,c,d,fr,mem,((ed a b).mpr (.inl (.inl ⟨rfl,rfl⟩))).2.2,
      ((ed c d).mpr (.inr (.inl ⟨rfl,rfl⟩))).2.2,co,?_⟩
    intro x y xy;rcases split x y xy with z|z;exact .inr (.inr z)
    rcases (ed x y).mp ⟨z.1,z.2,xy⟩ with p|p;exact .inl p;exact .inr (.inl p)
  · rintro ⟨sg,a,b,c,d,fr,mem,eb⟩
    have pm(x y:V)(p:SlotsEdge a b c d x y):x∈T ∧ y∈T ∧ G x y:=by
      rcases p with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨(mem _).mpr (.inl rfl),(mem _).mpr (.inr (.inl rfl)),eb.1⟩
      · exact ⟨(mem _).mpr (.inr (.inl rfl)),(mem _).mpr (.inl rfl),sg.2 _ _ eb.1⟩
      · exact ⟨(mem _).mpr (.inr (.inr (.inl rfl))),(mem _).mpr (.inr (.inr (.inr rfl))),eb.2.1⟩
      · exact ⟨(mem _).mpr (.inr (.inr (.inr rfl))),(mem _).mpr (.inr (.inr (.inl rfl))),sg.2 _ _ eb.2.1⟩
    refine ⟨sg,?_,eb.2.2.1,(framesModel K nd width).mpr ⟨a,b,c,d,fr,mem,?_⟩⟩
    · intro x y e;rcases eb.2.2.2 x y e with h|h|h
      · have p:=pm x y (.inl h);exact .inr ⟨p.1,p.2.1⟩
      · have p:=pm x y (.inr h);exact .inr ⟨p.1,p.2.1⟩
      · exact .inl h
    · intro x y;constructor
      · intro h;rcases eb.2.2.2 x y h.2.2 with h|h|v;exact .inl h;exact .inr h;exact False.elim (off x v.1 h.1)
      · intro z;exact pm x y z
#print axioms motifDescribe
end A5.Components
