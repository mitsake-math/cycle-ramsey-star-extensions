import A5TypedProduct
namespace A5.Components
variable {V:Type} [DecidableEq V]
def TripDuo(G:Graph V)(S T:List V):Prop:=OuterPiece IsPthree G S T ∨ OuterPiece IsPthree G T S
omit [DecidableEq V] in
theorem splitFlip{G:Graph V}{S T:List V}(p:SplitRegion G S T):SplitRegion G T S:=fun x y e=>(p x y e).elim Or.inr Or.inl
omit [DecidableEq V] in
theorem inducedLift{G:Graph V}{S:List V}(co:ConnectedOn (OnSet G S) S):ConnectedOn G S:=
  fun f inv=>co f (fun x y e=>inv x y e.2.2)
omit [DecidableEq V] in
theorem duoData{G:Graph V}{S T:List V}(p:TripDuo G S T):Simple G ∧ SplitRegion G S T ∧ ConnectedOn G S ∧ ConnectedOn G T:=by
  rcases p with h|h
  · exact ⟨h.1,h.2.1,h.2.2.1,inducedLift (pConnected h.2.2.2)⟩
  · exact ⟨h.1,splitFlip h.2.1,inducedLift (pConnected h.2.2.2),h.2.2.1⟩
theorem duoCases{G:Graph V}{S T:List V}(off:∀x,x∈S→x∉T):
    TripDuo G S T ↔ TypedPair ConnectedOn IsPthree G S T ∨ TypedPair IsPthree NotP G S T:=by
  classical
  constructor
  · intro p;obtain ⟨sg,sp,cs,ct⟩:=duoData p
    have c:=splitClosed off sp;have ds:=induceConnected sg cs c.1;have dt:=induceConnected sg ct c.2
    by_cases t:IsPthree (OnSet G T) T
    · exact .inl ⟨sg,sp,ds,t⟩
    · have s: IsPthree (OnSet G S) S:=by rcases p with h|h;exact False.elim (t h.2.2.2);exact h.2.2.2
      exact .inr ⟨sg,sp,s,dt,t⟩
  · rintro (⟨sg,sp,cs,pt⟩|⟨sg,sp,ps,ct,_⟩)
    · exact .inl ⟨sg,sp,inducedLift cs,pt⟩
    · exact .inr ⟨sg,splitFlip sp,inducedLift ct,ps⟩
theorem fifteenDuo(S T:List V)(ns:S.Nodup)(nt:T.Nodup)(s:S.length=3)(t:T.length=3)(off:∀x,x∈S→x∉T):
    ∃F:List (Graph V),F.Nodup ∧ F.length=15 ∧ ∀G,G∈F ↔ TripDuo G S T:=by
  obtain ⟨A,na,ca,pa⟩:=allConnectedThree S ns s
  obtain ⟨B,nb,cb,pb⟩:=familyThree T nt t
  obtain ⟨U,nu,cu,pu⟩:=typedCells ConnectedOn IsPthree S T off A B na nb pa pb
  obtain ⟨A',na',ca',pa'⟩:=familyThree S ns s
  obtain ⟨B',nb',cb',pb'⟩:=connectedNotPath T nt t
  obtain ⟨W,nw,cw,pw⟩:=typedCells IsPthree NotP S T off A' B' na' nb' pa' pb'
  have nd:(U++W).Nodup:=by
    refine List.pairwise_append.mpr ⟨nu,nw,?_⟩;intro G u D w eq;subst D
    exact ((pw _).mp w).2.2.2.2 (((pu _).mp u).2.2.2)
  refine ⟨U++W,nd,by rw [List.length_append,cu,cw,ca,cb,ca',cb'],?_⟩
  intro G;rw [List.mem_append,pu,pw,duoCases off]
#print axioms fifteenDuo
end A5.Components
