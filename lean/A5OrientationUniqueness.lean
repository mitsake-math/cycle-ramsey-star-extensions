import A5PartitionUniqueness
namespace A5
set_option grind.warning false
variable {V:Type} [DecidableEq V]
private def edgeSlot (i:Fin 5):Fin 4×Fin 4 :=
  ([(0,1),(0,2),(0,3),(1,2),(1,3)]:List (Fin 4×Fin 4))[i.val]'i.isLt
private theorem slotSep : ∀i j,edgeSlot i=edgeSlot j ∨ edgeSlot i=(edgeSlot j).swap → i=j:=by decide
theorem largeOrientationUnique {F R B:Graph V} {n k:Nat} (o:Old F R B) (a:Large R B n k)
    (b:Large B R n k) (room:(k-1)+4≤n-1) : False:=by
  classical
  obtain ⟨f,inj,both⟩:=fourIntersection a.p b.p room
  obtain ⟨x,y,z,w,blue⟩:=twoInteriorEdges o.2.1 a
  obtain ⟨A,B',C,D,red⟩:=twoInteriorEdges o.1 b
  let P (v w:V) (i:Fin 5):=Pair v w (f (edgeSlot i).1) (f (edgeSlot i).2)
  have un {v w:V} {i j:Fin 5} (h:P v w i) (g:P v w j):i=j:=by
    have same: (f (edgeSlot i).1=f (edgeSlot j).1 ∧ f (edgeSlot i).2=f (edgeSlot j).2) ∨
        (f (edgeSlot i).1=f (edgeSlot j).2 ∧ f (edgeSlot i).2=f (edgeSlot j).1):=by
      dsimp [P,Pair] at h g;grind
    rcases same with ⟨e1,e2⟩|⟨e1,e2⟩
    · exact slotSep _ _ (.inl (Prod.ext (inj _ _ e1) (inj _ _ e2)))
    · exact slotSep _ _ (.inr (Prod.ext (inj _ _ e1) (inj _ _ e2)))
  let pick (v w:V):Fin 5:=if h:∃i,P v w i then Classical.choose h else 0
  have choose (v w:V) (i:Fin 5) (h:P v w i):i=pick v w:=by
    have ex:∃j,P v w j:=⟨i,h⟩
    apply un h;simpa [pick,ex] using Classical.choose_spec ex
  let t:=[pick x y,pick z w,pick A B',pick C D]
  have sub:List.finRange 5⊆t:=by
    intro i _
    have ne: f (edgeSlot i).1≠f (edgeSlot i).2:=fun e=>(by decide : ∀j,(edgeSlot j).1≠(edgeSlot j).2) i (inj _ _ e)
    rcases o.2.2.1 _ _ ne with r|bl
    · rcases red _ _ (both _).2 (both _).2 r with h|h
      · simp [t,choose A B' i h]
      · simp [t,choose C D i h]
    · rcases blue _ _ (both _).1 (both _).1 bl with h|h
      · simp [t,choose x y i h]
      · simp [t,choose z w i h]
  have impossible:=size_le (by decide : (List.finRange 5).Nodup) sub
  simp [t] at impossible
theorem uniqueSOutsideSix {F R B:Graph V} {n k:Nat} (o:Old F R B) (a:Large R B n k)
    (hk:3≤k) (hn:2*k≤n) (notSix:¬(n=6 ∧ k=3)) :
    (∀b:Large R B n k,∀i,i∈a.p.u ↔ i∈b.p.u) ∧ ¬Nonempty (Large B R n k):=by
  have room:(k-1)+4≤n-1:=by omega
  exact ⟨fun b=>largePartUnique o a b room,fun ⟨b⟩=>largeOrientationUnique o a b room⟩
#print axioms uniqueSOutsideSix
end A5

