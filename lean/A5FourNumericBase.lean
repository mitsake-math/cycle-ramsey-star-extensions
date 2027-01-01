import A5FourSlotFormula
import A5NineSpectra
namespace A5.Components
open TCount
def sFourValue(N:Nat):Nat:=numberA N 4+binom N 6*150+numberOutside N 3 4
theorem fourNumericBase(N t:Nat)(eq:sFourValue N=t):
    let H:=finiteHost N;countS (allGraphs H.all H.nd) (fun G=>InSlot H G 4)=t:=by
  let H:=finiteHost N;have hs:H.all.length=N:=by simp [H,finiteHost]
  exact (mThreeS0 H).trans ((congrArg sFourValue hs).trans eq)
theorem leaf5Cache:leafNumber 5=475:=by rw [leafEval 5 (by decide)];decide +kernel
theorem valueFourAny(N a b c:Nat)(x:binom N 5=a)(y:binom N 6=b)(z:binom N 7=c):
    sFourValue N=a*475+b*(15*38)+b*150+c*(35*(4*3)):=by
  unfold sFourValue numberA numberOutside
  simp only [Nat.reduceAdd,leaf5Cache,cv4,cv3,x,y,z]
  rfl
#print axioms fourNumericBase
end A5.Components
