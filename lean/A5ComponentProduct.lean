import A5SlotSupports
namespace A5.Components
variable {V:Type} [DecidableEq V]
def JoinG(C D:Graph V):Graph V:=fun x y=>C x y ∨ D x y
def SplitRegion(G:Graph V)(S T:List V):Prop:=∀x y,G x y→(x∈S ∧ y∈S) ∨ (x∈T ∧ y∈T)
def ClosedRegion(G:Graph V)(S:List V):Prop:=∀x y,x∈S→G x y→y∈S
def OuterPiece(P:Graph V→List V→Prop)(G:Graph V)(S T:List V):Prop:=Simple G ∧ SplitRegion G S T ∧ ConnectedOn G S ∧ P (OnSet G T) T
omit [DecidableEq V] in
theorem splitClosed{G:Graph V}{S T:List V}(off:∀x,x∈S→x∉T)(sp:SplitRegion G S T):
    ClosedRegion G S ∧ ClosedRegion G T:=by
  constructor
  · intro x y xm xy;rcases sp x y xy with h|h;exact h.2;exact False.elim (off x xm h.1)
  · intro x y xm xy;rcases sp x y xy with h|h;exact False.elim (off x h.1 xm);exact h.2
theorem connectedSingleSide{G:Graph V}(sg:Simple G){S T:List V}(co:ConnectedOn G S)(cl:ClosedRegion G T){x:V}(m:x∈S)(n:x∈T):S⊆T:=by
  intro y k;exact (walkCut n cl ((connectedIff sg S).mp co x y m k)).1
theorem induceConnected{G:Graph V}(sg:Simple G){S:List V}(co:ConnectedOn G S)(cl:ClosedRegion G S):ConnectedOn (OnSet G S) S:=by
  apply (connectedIff (simpleOnSet sg S) S).mpr
  intro x y mx my;exact (walkCut mx cl ((connectedIff sg S).mp co x y mx my)).2
omit [DecidableEq V] in
theorem joinSides{G:Graph V}{S T:List V}(sp:SplitRegion G S T):JoinG (OnSet G S) (OnSet G T)=G:=by
  funext x y;apply propext
  exact ⟨fun q=>q.elim (fun e=>e.2.2) (fun e=>e.2.2),fun e=>(sp x y e).elim (fun p=>.inl ⟨p.1,p.2,e⟩) (fun p=>.inr ⟨p.1,p.2,e⟩)⟩
omit [DecidableEq V] in
theorem projectJoin{C D:Graph V}{S T:List V}(su:Supported C S)(tu:Supported D T)(off:∀x,x∈S→x∉T):
    OnSet (JoinG C D) S=C ∧ OnSet (JoinG C D) T=D:=by
  constructor
  · funext x y;apply propext;refine ⟨fun e=>e.2.2.resolve_right (fun g=>off x e.1 (tu _ _ g).1),fun e=>⟨(su _ _ e).1,(su _ _ e).2,.inl e⟩⟩
  · funext x y;apply propext;refine ⟨fun e=>e.2.2.resolve_left (fun g=>off x (su _ _ g).1 e.1),fun e=>⟨(tu _ _ e).1,(tu _ _ e).2,.inr e⟩⟩
theorem fixedProduct(P:Graph V→List V→Prop)(S T:List V)(ns:S.Nodup)(pos:0<S.length)(off:∀x,x∈S→x∉T)
    (B:List (Graph V))(nb:B.Nodup)(sp:∀G,G∈B ↔ Simple G ∧ Supported G T ∧ P G T):
    ∃F:List (Graph V),F.Nodup ∧ F.length=ordinaryC S.length*B.length ∧ ∀G,G∈F ↔ OuterPiece P G S T:=by
  cases S with
  | nil=>simp at pos
  | cons a s=>
    let C:=connectedGraphs a s ns
    have cp(G:Graph V):G∈C ↔ Simple G ∧ Supported G (a::s) ∧ ConnectedOn G (a::s):=connectedGraphsIff a s ns G
    obtain ⟨nc,sz⟩:=ordinaryConnectedCount a s ns
    let F:=(cart C B).map (fun z=>JoinG z.1 z.2)
    have nd:F.Nodup:=by
      apply List.pairwise_map.mpr;apply (cartND nc nb).imp_of_mem
      intro x y mx my ne eq;apply ne
      have l:=(cartMem.mp mx);have r:=cartMem.mp my
      have xx:=projectJoin ((cp _).mp l.1).2.1 ((sp _).mp l.2).2.1 off
      have yy:=projectJoin ((cp _).mp r.1).2.1 ((sp _).mp r.2).2.1 off
      apply Prod.ext
      · exact xx.1.symm.trans ((congrArg (fun G=>OnSet G (a::s)) eq).trans yy.1)
      · exact xx.2.symm.trans ((congrArg (fun G=>OnSet G T) eq).trans yy.2)
    have card:F.length=ordinaryC (a::s).length*B.length:=by
      simp only [F,List.length_map,cart,flatLen,cartConst];change C.length*B.length=_;rw [show C.length=ordinaryC (a::s).length from sz]
    refine ⟨F,nd,card,?_⟩;intro G;constructor
    · intro m;obtain ⟨z,memZ,rfl⟩:=List.mem_map.mp m;obtain ⟨u,v⟩:=cartMem.mp memZ
      obtain ⟨sc,su,co⟩:=(cp _).mp u;obtain ⟨sd,tu,outer⟩:=(sp _).mp v
      refine ⟨⟨fun x h=>h.elim (sc.1 x) (sd.1 x),fun x y h=>h.elim (fun e=>.inl (sc.2 x y e)) (fun e=>.inr (sd.2 x y e))⟩,
        fun x y h=>h.elim (fun p=>.inl (su _ _ p)) (fun p=>.inr (tu _ _ p)),
        fun f inv=>co f (fun x y e=>inv x y (.inl e)),?_⟩
      rwa [(projectJoin su tu off).2]
    · rintro ⟨sg,split,co,p⟩;let A:=OnSet G (a::s);let D:=OnSet G T
      have ca:A∈C:=(cp _).mpr ⟨simpleOnSet sg _,fun _ _ e=>⟨e.1,e.2.1⟩,induceConnected sg co (splitClosed off split).1⟩
      have db:D∈B:=(sp _).mpr ⟨simpleOnSet sg _,fun _ _ e=>⟨e.1,e.2.1⟩,p⟩
      exact List.mem_map.mpr ⟨(A,D),cartMem.mpr ⟨ca,db⟩,joinSides split⟩
#print axioms fixedProduct
end A5.Components
