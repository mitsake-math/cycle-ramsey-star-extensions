import A5OrdinaryCertified
namespace A5.FiniteCheck
open Interval
def noHexByEdges {V:Type}[DecidableEq V](g:BGraph V):Prop:=
  ∀a b,g a b=true→∀c,g b c=true→∀d,g c d=true→∀e,g d e=true→∀f,g e f=true→g f a=true→¬[a,b,c,d,e,f].Nodup
theorem hexPruned{V:Type}[DecidableEq V]{g:BGraph V}(free:noHexByEdges g):¬Nonempty (Cycle (rel g) 6):=by
  intro ex;obtain ⟨a,b,c,d,e,f,nd,ab,bc,cd,de,ef,fa⟩:=(sixIff _).mp ex
  exact free a b ab c bc d cd e de f ef fa nd
set_option maxRecDepth 100000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 0

def thirdBlueMax:BGraph (Fin 7):=fromBits 7 [122, 116, 0, 0, 96, 64, 0]
theorem thirdBlueMaxFree:¬Nonempty (Cycle (rel thirdBlueMax) 6):=hexPruned (by unfold noHexByEdges;decide +kernel)
#print axioms thirdBlueMaxFree
def thirdRedNoXY:BGraph (Fin 7):=fromBits 7 [4, 8, 120, 112, 96, 64, 0]
theorem thirdRedNoXYFree:¬Nonempty (Cycle (rel thirdRedNoXY) 6):=hexPruned (by unfold noHexByEdges;decide +kernel)
#print axioms thirdRedNoXYFree
def thirdRedWithXY:BGraph (Fin 7):=fromBits 7 [6, 8, 120, 112, 0, 0, 0]
theorem thirdRedWithXYFree:¬Nonempty (Cycle (rel thirdRedWithXY) 6):=hexPruned (by unfold noHexByEdges;decide +kernel)
#print axioms thirdRedWithXYFree
end A5.FiniteCheck
