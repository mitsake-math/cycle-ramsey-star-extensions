import A5OrdinaryCatalogBasis
namespace A5.Components
open TCount
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem scalarOneZero:scalar 0 1=1:=by rw [scalar]; decide +kernel
theorem scalarTwoZero:scalar 0 2=1:=by
  rw [scalar]
  change free 2 0 - (binom 1 0 * scalar 0 1 * free 1 0 + 0)=1
  rw [scalarOneZero];decide +kernel
theorem decorZero(q:Nat):decoratedScalar q 0 0=1:=by rw [decoratedScalar]
theorem decorOneZero(q:Nat):decoratedScalar q 0 1=1+q:=by
  rw [decoratedScalar]
  change binom 0 0*scalar 0 1*factor q 1 0*decoratedScalar q 0 0 + 0=1+q
  simp [scalarOneZero,decorZero,factor,binom]
theorem decorTwoZero(q:Nat):decoratedScalar q 0 2=(1+q)*(1+q)+(1+q*3):=by
  rw [decoratedScalar]
  change binom 1 0*scalar 0 1*factor q 1 0*decoratedScalar q 0 1+
    (binom 1 1*scalar 0 2*factor q 2 0*decoratedScalar q 0 0+0)=_
  simp [scalarOneZero,scalarTwoZero,decorZero,decorOneZero,factor,binom]
theorem ordinaryEightTotal:allFormula 8 3 0=113472:=by
  change 0+(1*binom 9 2*((1+(1+0)*pairsN 7)*decoratedScalar 7 0 2+7*(((1+0)*(7-1))*((1+0)*pairsN (7-1))*free 2 0)))=113472
  rw [decorTwoZero];decide +kernel
theorem ordinaryNineTotal:allFormula 9 3 0=247446:=by
  rw [allFormula,if_neg (by decide),regularZ,if_pos (by decide),if_pos (by decide),termS]
  rw [show CriticalSize 9 3=10 by decide,show sFactor 9 3=1 by decide]
  rw [fixedFormula]
  simp only [show 9-1=8 by decide,show 3-1=2 by decide,decorTwoZero]
  decide +kernel
#print axioms ordinaryEightTotal
#print axioms ordinaryNineTotal
end A5.Components

