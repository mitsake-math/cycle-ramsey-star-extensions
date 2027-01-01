import A5BridgeFinite
namespace A5.Components
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem bridgeSmall:ordinaryB 1=1 ∧ ordinaryB 2=0 ∧ ordinaryB 3=1 ∧ ordinaryB 4=10 ∧ ordinaryB 5=253:=by
  simp only [bFiniteCorrect];decide +kernel
#print axioms bridgeSmall
end A5.Components
