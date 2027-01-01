import A5BridgelessLabels
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
theorem bridgeJoin{u X:List V}(inc:X⊆u)(L:Tmpl X)(R:Tmpl (rest u X)):
    HasBridge (join inc L R).red ↔ HasBridge L.red ∨ HasBridge R.red:=by
  classical
  constructor
  · rintro ⟨x,y,ed,f,iv,ne⟩
    rcases ed with left|right
    · exact .inl ⟨x,y,left,f,fun a b h=>iv a b ⟨.inl h.1,h.2⟩,ne⟩
    · exact .inr ⟨x,y,right,f,fun a b h=>iv a b ⟨.inr h.1,h.2⟩,ne⟩
  · rintro (⟨x,y,ed,f,iv,ne⟩|⟨x,y,ed,f,iv,ne⟩)
    · refine ⟨x,y,.inl ed,fun z=>if z∈X then f z else f x,?_,?_⟩
      · intro a b h;rcases h.1 with l|r
        · simpa [(L.lr _ _ l).1,(L.lr _ _ l).2] using iv a b ⟨l,h.2⟩
        · simp [(restIff.mp (R.lr _ _ r).1).2,(restIff.mp (R.lr _ _ r).2).2]
      · simpa [(L.lr _ _ ed).1,(L.lr _ _ ed).2] using ne
    · refine ⟨x,y,.inr ed,fun z=>if z∈X then f x else f z,?_,?_⟩
      · intro a b h;rcases h.1 with l|r
        · simp [(L.lr _ _ l).1,(L.lr _ _ l).2]
        · simpa [(restIff.mp (R.lr _ _ r).1).2,(restIff.mp (R.lr _ _ r).2).2] using iv a b ⟨r,h.2⟩
      · simpa [(restIff.mp (R.lr _ _ ed).1).2,(restIff.mp (R.lr _ _ ed).2).2] using ne
noncomputable def bWt {u:List V}(t:Tmpl u):Nat:=by classical exact if HasBridge t.red then 0 else Components.wt 0 t
theorem bJoin {u X:List V}(inc:X⊆u)(canon:u.filter (fun x=>decide (x∈X))=X)(L:Tmpl X)(R:Tmpl (rest u X)):
    bWt (join inc L R)=bWt L*bWt R:=by
  classical by_cases l:HasBridge L.red <;> by_cases r:HasBridge R.red <;> simp [bWt,bridgeJoin,l,r,joinWeight inc canon]
noncomputable def bConnected(a:V)(u:List V)(nd:u.Nodup):Nat:=((connL a u nd).map bWt).sum
omit [DecidableEq V] in
theorem bLengths{u:List V}(L:List (Tmpl u)):((toPlainGraphs L).filter (fun G=>by classical exact decide (¬HasBridge G))).length=(L.map bWt).sum:=by
  classical
  induction L with|nil=>rfl|cons a l ih=>by_cases p:IsPlain a <;> by_cases j:HasBridge a.red <;> simp_all [toPlainGraphs,pureList,p,j,bWt,plainWt,Nat.add_comm]
theorem bConnectedValue{u:List V}(nd:u.Nodup){a:V}(ma:a∈u):bConnected a u nd=ordinaryB u.length:=by
  classical
  let L:=toPlainGraphs (connL a u nd)
  let B:=L.filter (fun G=>decide (¬HasBridge G))
  have eq(G:Graph V):G∈B ↔ G∈bGraphs u nd:=by
    rw [bGraphsIff];simp only [B,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨g,no⟩;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp g
      have c:=memConn.mp (pureListIff.mp ht).1
      exact ⟨t.sr,t.lr,(connectedIff t.sr _).mpr (fun i j mi mj=>((c i mi).flip t.sr).concat (c j mj)),no⟩
    · rintro ⟨sg,sp,c,no⟩;refine ⟨List.mem_map.mpr ⟨liftPlain sg sp,pureListIff.mpr ⟨memConn.mpr ?_,liftIsPlain sg sp⟩,rfl⟩,no⟩
      intro x mx;exact (connectedIff sg _).mp c a x ma mx
  have ndB:B.Nodup:=(graphListND (connND (a:=a) (nd:=nd))).filter _
  have le:=Nat.le_antisymm (size_le ndB (fun x m=>(eq x).mp m)) (size_le (bND nd) (fun x m=>(eq x).mpr m))
  exact (bLengths (connL a u nd)).symm.trans (le.trans (bridgelessBySize nd rfl (List.length_pos_of_mem ma)))
#print axioms bridgeJoin
#print axioms bConnectedValue
end A5.Components
