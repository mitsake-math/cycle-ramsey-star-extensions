import A5BridgeCutCheck
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
theorem testBIff {u:List V}(nd:u.Nodup){E:List (V×V)}(m:E∈powers (edges u)):
    testB u E=true ↔ ConnectedOn (fromPairs E) u ∧ ¬HasBridge (fromPairs E):=by
  classical
  have sp:=pairsSimple nd m
  rw [robustCutIff sp.1 sp.2,testB,List.all_eq_true]
  constructor
  · intro each p i j mi mj sep
    let S:=u.filter p;let s:=fun x=>decide (x∈S)
    have sj(x:V)(mx:x∈u):s x=p x:=by simp [s,S,mx]
    have sub:E⊆edges u:=(powerSub m).subset
    have cc:crossed s E=crossed p E:=by apply List.filter_congr;intro e me;have v:=keyMem (sub me);simp [sj _ v.1,sj _ v.2]
    have good:= (properPass S).mp (each S (powerFilter _ _))
    have two:2≤(crossed s E).length:=by
      by_cases ei:p i=true
      · have ej:p j=false:=by cases h:p j with|false=>rfl|true=>exact False.elim (sep (ei.trans h.symm))
        exact good i j mi mj (by simp [S,mi,ei]) (by simp [S,ej])
      · have fi:p i=false:=by cases h:p i with|false=>rfl|true=>exact False.elim (ei h)
        have ej:p j=true:=by cases h:p j with|true=>rfl|false=>exact False.elim (sep (fi.trans h.symm))
        exact good j i mj mi (by simp [S,mj,ej]) (by simp [S,fi])
    exact (cutTwo nd m p mi mj).mpr (cc ▸ two)
  · intro cuts S _;apply (properPass S).mpr;intro i j mi mj ha hb
    let p:=fun x=>decide (x∈S)
    exact (cutTwo nd m p mi mj).mp (cuts p i j mi mj (by simp [p,ha,hb]))
def bChoices(u:List V):List (List (V×V)):=(powers (edges u)).filter (testB u)
theorem choicesCard{u:List V}(nd:u.Nodup):(bChoices u).length=(bGraphs u nd).length:=by
  classical
  let L:=(bChoices u).map fromPairs
  have mem(G:Graph V):G∈L ↔ G∈bGraphs u nd:=by
    rw [bGraphsIff];constructor
    · intro h;obtain ⟨e,me,rfl⟩:=List.mem_map.mp h;obtain ⟨v,b⟩:=List.mem_filter.mp me;have sg:=pairsSimple nd v
      exact ⟨sg.1,sg.2,(testBIff nd v).mp b⟩
    · rintro ⟨sg,sp,c,b⟩;let E:=pickEdges u G
      have m:E∈powers (edges u):=powerFilter _ _
      have eq:fromPairs E=G:=afterPick sg sp
      exact List.mem_map.mpr ⟨E,List.mem_filter.mpr ⟨m,(testBIff nd m).mpr (eq.symm ▸ (show ConnectedOn G u ∧ ¬HasBridge G from ⟨c,b⟩))⟩,eq⟩
  have nl:L.Nodup:=by
    apply List.pairwise_map.mpr
    have n:(bChoices u).Nodup:=(powerND (allKeysND nd)).filter _
    apply n.imp_of_mem;intro e f me mf ne eq;apply ne;have t:=congrArg (pickEdges u) eq
    rwa [pickAfter nd (List.mem_filter.mp me).1,pickAfter nd (List.mem_filter.mp mf).1] at t
  have res:L.length=(bGraphs u nd).length:=Nat.le_antisymm (size_le nl (fun x h=>(mem x).mp h)) (size_le (bND nd) (fun x h=>(mem x).mpr h))
  simpa only [L,List.length_map] using res
def bFinite(j:Nat):Nat:=(bChoices (List.finRange j)).length
theorem bFiniteCorrect(j:Nat):ordinaryB j=bFinite j:=(choicesCard (finiteHost j).nd).symm
#print axioms bFiniteCorrect
end A5.Components
