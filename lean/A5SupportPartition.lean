import A5ConnectedPrescriptions
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
def Active(G:Graph V)(x:V):Prop:=∃y,G x y
def NoIsolates(G:Graph V)(u:List V):Prop:=∀x,x∈u→Active G x
noncomputable def activeGraphs(u:List V):List (Graph V):=by
  classical exact if nd:u.Nodup then (allGraphs u nd).filter (fun G=>decide (NoIsolates G u)) else []
theorem activeIff{u:List V}(nd:u.Nodup)(G:Graph V):G∈activeGraphs u ↔ Simple G ∧ Supported G u ∧ NoIsolates G u:=by
  classical simp [activeGraphs,nd,allGraphsIff,and_assoc]
theorem activeND(u:List V):(activeGraphs u).Nodup:=by
  classical by_cases nd:u.Nodup
  · rw [activeGraphs,dif_pos nd];exact (allGraphsSize nd).1.filter _
  · simp [activeGraphs,nd]
noncomputable def supportKey(u:List V)(G:Graph V):List V:=by classical exact u.filter fun x=>decide (Active G x)
theorem uniqueKey{u X:List V}{i:Nat}(nd:u.Nodup)(m:X∈subs u i){G:Graph V}(g:G∈activeGraphs X):X=supportKey u G:=by
  classical
  obtain ⟨_,su,ni⟩:=(activeIff ((subsSound m).1.nodup nd) G).mp g
  have live(x:V):x∈X ↔ Active G x:=⟨ni _,fun ⟨y,e⟩=>(su _ _ e).1⟩
  exact (subsCanonical nd m).symm.trans (List.filter_congr (fun x _=>decide_eq_decide.mpr (live x)))
noncomputable def supportLayer(u:List V)(i:Nat):List (Graph V):=(subs u i).flatMap activeGraphs
noncomputable def supportPieces(u:List V):List (Graph V):=(List.range (u.length+1)).flatMap (supportLayer u)
theorem layerKeySize {u:List V}(nd:u.Nodup){i:Nat}{G:Graph V}(m:G∈supportLayer u i):(supportKey u G).length=i:=by
  obtain ⟨X,x,g⟩:=List.mem_flatMap.mp m
  rw [←uniqueKey nd x g];exact (subsSound x).2
theorem layerND {u:List V}(nd:u.Nodup)(i:Nat):(supportLayer u i).Nodup:=by
  refine List.pairwise_flatMap.mpr ⟨fun X _=>activeND X,?_⟩
  apply (subsNodup nd i).imp_of_mem
  intro X Y mx my ne a ma b mb eq;subst b;exact ne ((uniqueKey nd mx ma).trans (uniqueKey nd my mb).symm)
theorem piecesND {u:List V}(nd:u.Nodup):(supportPieces u).Nodup:=by
  refine List.pairwise_flatMap.mpr ⟨fun i _=>layerND nd i,?_⟩
  exact List.nodup_range.imp (fun ne x mx y my eq=>by subst y;exact ne ((layerKeySize nd mx).symm.trans (layerKeySize nd my)))
theorem piecesIff {u:List V}(nd:u.Nodup)(G:Graph V):G∈supportPieces u ↔ G∈allGraphs u nd:=by
  classical
  constructor
  · intro h
    obtain ⟨i,_,mi⟩:=List.mem_flatMap.mp h
    obtain ⟨X,xi,g⟩:=List.mem_flatMap.mp mi
    obtain ⟨sg,su,_⟩:=(activeIff ((subsSound xi).1.nodup nd) G).mp g
    exact (allGraphsIff nd G).mpr ⟨sg,fun x y e=>⟨(subsSound xi).1.subset (su x y e).1,(subsSound xi).1.subset (su x y e).2⟩⟩
  · intro h;obtain ⟨sg,su⟩:=(allGraphsIff nd G).mp h
    let X:=supportKey u G
    have mem(x:V):x∈X ↔ x∈u ∧ Active G x:=by simp [X,supportKey]
    have xs:X∈subs u X.length:=subsFilter u _
    have q:X.length≤u.length:=(subsSound xs).1.length_le
    refine List.mem_flatMap.mpr ⟨X.length,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨X,xs,(activeIff ((subsSound xs).1.nodup nd) G).mpr ⟨sg,?_,?_⟩⟩⟩
    · intro x y e;exact ⟨(mem _).mpr ⟨(su _ _ e).1,y,e⟩,(mem _).mpr ⟨(su _ _ e).2,x,sg.2 _ _ e⟩⟩
    · exact fun x h=>(mem x).mp h |>.2
theorem supportPerm{u:List V}(nd:u.Nodup):(supportPieces u).Perm (allGraphs u nd):=by
  classical
  have sub:supportPieces u ⊆ allGraphs u nd:=fun G h=>(piecesIff nd G).mp h
  have rev:allGraphs u nd⊆supportPieces u:=fun G h=>(piecesIff nd G).mpr h
  exact permSameLength (piecesND nd) sub (Nat.le_antisymm (size_le (piecesND nd) sub) (size_le (allGraphsSize nd).1 rev))
#print axioms uniqueKey
#print axioms supportPerm
end A5.Components
