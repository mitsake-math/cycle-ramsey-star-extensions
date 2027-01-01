import A5FourGadgets
namespace A5.Components
variable {V:Type} [DecidableEq V]
inductive Kind|path|matching deriving DecidableEq
def Kind.width:Kind→Nat|.path=>3|.matching=>4
def Kind.cap:Kind→Nat|.path=>3|.matching=>2
def Model:Kind→Graph V→List V→Prop|.path=>IsPthree|.matching=>Perfect
def SlotKind:Kind→Graph V→Nat→Prop|.path=>PathSlot|.matching=>DoubleEdgeSlot
def Frame(K:Kind)(a b c d:V):Prop:=a≠b ∧ c≠d ∧ a≠c ∧ a≠d ∧ (match K with|.path=>b=c|.matching=>b≠c ∧ b≠d)
def Names(a b c d x:V):Prop:=x=a ∨ x=b ∨ x=c ∨ x=d
def SlotsEdge(a b c d:V):Graph V:=fun x y=>Pair a b x y ∨ Pair c d x y
theorem framesModel(K:Kind){G:Graph V}{T:List V}(nd:T.Nodup)(len:T.length=K.width):
    Model K G T ↔ ∃a b c d,Frame K a b c d ∧ (∀x,x∈T ↔ Names a b c d x) ∧ ∀x y,G x y ↔ SlotsEdge a b c d x y:=by
  classical
  cases K with
  | path=>
    constructor
    · rintro ⟨b,bm,rfl⟩;obtain ⟨a,d,ab,ad,bd,mem⟩:=markedThree nd len bm
      exact ⟨a,b,b,d,⟨ab,bd,ab,ad,rfl⟩,fun x=>by simpa [Names] using mem x,starThreeEdges ab bd mem⟩
    · rintro ⟨a,b,c,d,⟨ab,cd,_,_,eq⟩,mem,ed⟩
      change b=c at eq;subst c
      have mm(x:V):x∈T ↔ x=a ∨ x=b ∨ x=d:=by simpa [Names] using mem x
      refine ⟨b,(mm b).mpr (.inr (.inl rfl)),?_⟩;funext x y;apply propext;exact (ed x y).trans (starThreeEdges ab cd mm x y).symm
  | matching=>
    constructor
    · intro p;obtain ⟨a,b,c,d,ab,cd,ac,ad,bc,bd,mem,ed⟩:=fourPerfectForm nd len p
      exact ⟨a,b,c,d,⟨ab,cd,ac,ad,bc,bd⟩,mem,ed⟩
    · rintro ⟨a,b,c,d,⟨ab,cd,ac,ad,bc,bd⟩,mem,edge⟩
      let mate:=fun x=>if x=a then b else if x=b then a else if x=c then d else c
      have only(x y:V)(e:G x y):y=mate x:=by
        rcases (edge _ _).mp e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp_all [mate,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
      have simple:Simple G:=by
        constructor
        · intro x e;rcases (edge _ _).mp e with (p|p)|(p|p);exact ab (p.1.symm.trans p.2);exact ab (p.2.symm.trans p.1);exact cd (p.1.symm.trans p.2);exact cd (p.2.symm.trans p.1)
        · intro x y e;apply (edge _ _).mpr;rcases (edge _ _).mp e with p|p
          · exact .inl ((ColourWords.hitSymm x y (a,b)).mp p)
          · exact .inr ((ColourWords.hitSymm x y (c,d)).mp p)
      have live(x:V):Active G x ↔ x∈T:=by
        rw [mem];constructor
        · rintro ⟨y,e⟩;rcases (edge _ _).mp e with (p|p)|(p|p)
          · exact .inl p.1
          · exact .inr (.inl p.1)
          · exact .inr (.inr (.inl p.1))
          · exact .inr (.inr (.inr p.1))
        · rintro (rfl|rfl|rfl|rfl)
          · exact ⟨_,(edge _ _).mpr (.inl (.inl ⟨rfl,rfl⟩))⟩
          · exact ⟨_,(edge _ _).mpr (.inl (.inr ⟨rfl,rfl⟩))⟩
          · exact ⟨_,(edge _ _).mpr (.inr (.inl ⟨rfl,rfl⟩))⟩
          · exact ⟨_,(edge _ _).mpr (.inr (.inr ⟨rfl,rfl⟩))⟩
      exact ⟨simple,fun x y e=>⟨(live x).mp ⟨_,e⟩,(live y).mp ⟨_,simple.2 _ _ e⟩⟩,
        fun x y z e g=>(only x y e).trans (only x z g).symm,fun x m=>(live x).mpr m⟩
theorem motifFamily(K:Kind)(T:List V)(nd:T.Nodup)(le:T.length=K.width):
    ∃F:List (Graph V),F.Nodup ∧ F.length=3 ∧ ∀G,G∈F ↔ Simple G ∧ Supported G T ∧ Model K G T:=by
  cases K
  · exact familyThree T nd le
  · exact familyFour T nd le
#print axioms framesModel
#print axioms motifFamily
end A5.Components
