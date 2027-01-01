import A5Figure3
import A5Figure4
namespace A5.FiniteCheck
open Components TCount Equality ColourWords
variable {V:Type}[DecidableEq V]
def edgesN (H:Host V)(g:BGraph V):Nat:=((edges H.all).filter (fun e=>g e.1 e.2)).length
omit [DecidableEq V] in
theorem edgesCorrect(H:Host V)(g:BGraph V):edgesN H g=edgeCount (rel g) H.all:=by
  rw [←countEdgeKeys];unfold edgesN;apply congrArg List.length;apply List.filter_congr
  intro e _;apply Bool.eq_iff_iff.mpr;exact (flagEdge_iff ..).symm
theorem matchingSizeCap(H:Host V){F:Graph V}(sg:Simple F){k:Nat}(M:MatchingSlots F k):
    2*k≤(supportKey H.all F).length:=by
  let S:=(finiteHost k).all
  have q:=size_le (ndTips M (finiteHost k).nd) (w:=supportKey H.all F) (by
    intro x xm;obtain ⟨i,_,e⟩:=(tipsMem M S x).mp xm;apply (supportLive ..).mpr
    refine ⟨H.full x,?_⟩;rcases e with e|e
    · rw [e];exact ⟨_,M.edge i⟩
    · rw [e];exact ⟨_,sg.2 _ _ (M.edge i)⟩)
  simpa only [lenTips,finiteHost,List.length_finRange] using q
def left3 (i:Fin 3):Fin 13:=([0,2,4]:List (Fin 13))[i.val]!
def right3 (i:Fin 3):Fin 13:=([1,3,5]:List (Fin 13))[i.val]!
def diamondLeft (i:Fin 3):Fin 13:=([0,1,4]:List (Fin 13))[i.val]!
def diamondRight (i:Fin 3):Fin 13:=([2,3,5]:List (Fin 13))[i.val]!
theorem threeWitness (g:BGraph (Fin 13))(l r:Fin 3→Fin 13)(li:∀i j,l i=l j→i=j)(ri:∀i j,r i=r j→i=j)
    (dis:∀i j,l i≠r j)(ed:∀i,g (l i) (r i)=true):Nonempty (MatchingSlots (rel g) 3):=⟨⟨l,r,li,ri,dis,ed⟩⟩
def Signature (g:BGraph (Fin 13)):Prop:=
  let H:=finiteHost 13
  (supportKey H.all (rel g)).length=6 ∧ edgeCount (rel g) H.all=7 ∧ graphRank (rel g) H.all=5 ∧
    Nonempty (MatchingSlots (rel g) 3) ∧ ∀k,Nonempty (MatchingSlots (rel g) k)→k≤3
theorem signatureFrom (g:BGraph (Fin 13))(sg:Simple (rel g))(hs:(active (finiteHost 13) g).length=6)
    (he:edgesN (finiteHost 13) g=7)(hr:rank (finiteHost 13) g=5)(m:Nonempty (MatchingSlots (rel g) 3)):Signature g:=by
  rw [activeEq] at hs;refine ⟨hs,(edgesCorrect ..).symm.trans he,(rankCorrect _ _ sg).symm.trans hr,m,?_⟩
  rintro k ⟨M⟩;have b:=matchingSizeCap (finiteHost 13) sg M;rw [hs] at b;omega
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem twoTrianglesSignature:Signature (fromBits 13 twoTrianglesRows):=by
  apply signatureFrom _ (literalSimple ..) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact threeWitness _ left3 right3 (by decide) (by decide) (by decide) (by decide)
theorem diamondTailSignature:Signature (fromBits 13 diamondTailRows):=by
  apply signatureFrom _ (literalSimple ..) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact threeWitness _ diamondLeft diamondRight (by decide) (by decide) (by decide) (by decide)
#print axioms twoTrianglesSignature
#print axioms diamondTailSignature
end A5.FiniteCheck
