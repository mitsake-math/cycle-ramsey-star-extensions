import A5LeafGraft
namespace A5.Components
variable {V:Type} [DecidableEq V]
theorem enumerateGrafts(L:List V)(r:V)(T:List V)(nd:(L++r::T).Nodup):
    ∃F:List (Graph V),F.Nodup ∧ F.length=(r::T).length^L.length*ordinaryC (r::T).length ∧
      ∀G,G∈F ↔ LeafGraft G L (r::T):=by
  classical
  induction L with
  | nil=>
    have n:(r::T).Nodup:=nd;obtain ⟨nn,sz⟩:=ordinaryConnectedCount r T n
    refine ⟨connectedGraphs r T n,nn,by simpa using sz,?_⟩
    intro G;simp [LeafGraft,connectedGraphsIff]
  | cons a L ih=>
    let C:=r::T;let U:=L++C
    have tu:U.Nodup:=(List.nodup_cons.mp nd).2
    have aoff:a∉U:=(List.nodup_cons.mp nd).1
    obtain ⟨F,nf,flen,spec⟩:=ih tu
    let cell:=fun b=>F.map (addMate a b)
    have ax(b:V)(mb:b∈C)(G:Graph V):G∈cell b ↔ LeafGraft G (a::L) C ∧ G a b:=by
      constructor
      · intro m;obtain ⟨D,v,rfl⟩:=List.mem_map.mp m;exact ⟨graftGrow nd mb ((spec D).mp v),.inl (.inl ⟨rfl,rfl⟩)⟩
      · rintro ⟨g,e⟩;exact List.mem_map.mpr ⟨_,(spec _).mpr (graftDelete nd g e),removeAdd g.1 e⟩
    have cn(b:V):(cell b).Nodup:=by
      apply List.pairwise_map.mpr;apply nf.imp_of_mem;intro x y mx my ne e;apply ne
      have eq:=congrArg (fun G=>dropEdge G a b) e
      change dropEdge (addMate a b x) a b=dropEdge (addMate a b y) a b at eq
      rwa [graftErase aoff ((spec x).mp mx).2.1,graftErase aoff ((spec y).mp my).2.1] at eq
    have cc:C.Nodup:=(List.pairwise_append.mp tu).2.1
    have flat:(C.flatMap cell).Nodup:=by
      refine List.pairwise_flatMap.mpr ⟨fun x _=>cn x,?_⟩;apply cc.imp_of_mem
      intro b c mb mc ne G p D q e;subst D;obtain ⟨h,ab⟩:=(ax _ mb _).mp p;have ac:=((ax _ mc _).mp q).2
      obtain ⟨v,_,_,uni⟩:=h.2.2.2 a List.mem_cons_self;exact ne ((uni _ ab).trans (uni _ ac).symm)
    refine ⟨C.flatMap cell,flat,?_,?_⟩
    · rw [flatLen];simp only [cell,List.length_map,cartConst,flen,List.length_cons,Nat.pow_succ];dsimp only [C,List.length_cons];ac_rfl
    · intro G;constructor
      · intro m;obtain ⟨b,mb,mg⟩:=List.mem_flatMap.mp m;exact ((ax b mb G).mp mg).1
      · intro h;obtain ⟨b,mb,e,_⟩:=h.2.2.2 a List.mem_cons_self;exact List.mem_flatMap.mpr ⟨b,mb,(ax _ mb _).mpr ⟨h,e⟩⟩
/-- Count on fixed labels with specified leaves L; labels outside S may be present in the host but carry no edges. -/
theorem markedLeafCount(L:List V)(r:V)(T:List V)(nd:(L++r::T).Nodup)(large:3≤(L++r::T).length):
    countS (allGraphs (L++r::T) nd) (fun G=>ConnectedOn G (L++r::T) ∧ ∀x,x∈L→LeafAt G x)=
      (r::T).length^L.length*ordinaryC (r::T).length:=by
  obtain ⟨F,nf,sz,spec⟩:=enumerateGrafts L r T nd
  apply Eq.trans _ sz;apply countByEnumeration _ (allGraphsSize _).1 _ F nf;intro G;rw [spec,allGraphsIff]
  constructor
  · rintro ⟨s,u,c,h⟩;refine ⟨⟨s,u⟩,c,?_⟩;intro x mx
    obtain ⟨a,_,e,f⟩:=h x mx;exact ⟨a,e,f⟩
  · rintro ⟨⟨s,u⟩,c,h⟩;refine ⟨s,u,c,?_⟩;intro x mx
    obtain ⟨a,ma,_,e,f⟩:=prescribedNeighbours s nd large u c h x mx;exact ⟨a,ma,e,f⟩
#print axioms markedLeafCount
end A5.Components
