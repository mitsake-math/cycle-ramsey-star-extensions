import A5OrbitExhaustion
import A5OrbitWeights6x6
import A5OrbitWeights7x6
import A5OrbitWeights8x6
import A5OrbitWeights9x6
import A5OrbitWeights10x6
import A5OrbitWeights11x6
import A5OrbitWeights8x8
import A5OrbitWeights10x8
import A5FiguresOrbitRows
namespace A5.FiniteCheck
open Components
theorem Hist6x6Complete:CompleteCatalog 6 3 7 Hist6x6:=
  exhaust 6 3 7 Hist6x6 (by decide) (by decide) Hist6x6Separated Hist6x6Degrees Hist6x6Weights (by have c:FeasibleCard 6 3 7 2192:=allTwelveRowTotals.1;exact c)
#print axioms Hist6x6Complete
theorem Hist7x6Complete:CompleteCatalog 7 3 10 Hist7x6:=
  exhaust 7 3 10 Hist7x6 (by decide) (by decide) Hist7x6Separated Hist7x6Degrees Hist7x6Weights (by have c:FeasibleCard 7 3 10 46:=allTwelveRowTotals.2.1;exact c)
#print axioms Hist7x6Complete
theorem Hist8x6Complete:CompleteCatalog 8 3 9 Hist8x6:=
  exhaust 8 3 9 Hist8x6 (by decide) (by decide) Hist8x6Separated Hist8x6Degrees Hist8x6Weights (by have c:FeasibleCard 8 3 9 10579:=allTwelveRowTotals.2.2.1;exact c)
#print axioms Hist8x6Complete
theorem Hist9x6Complete:CompleteCatalog 9 3 10 Hist9x6:=
  exhaust 9 3 10 Hist9x6 (by decide) (by decide) Hist9x6Separated Hist9x6Degrees Hist9x6Weights (by have c:FeasibleCard 9 3 10 20266:=allTwelveRowTotals.2.2.2.1;exact c)
#print axioms Hist9x6Complete
theorem Hist10x6Complete:CompleteCatalog 10 3 11 Hist10x6:=
  exhaust 10 3 11 Hist10x6 (by decide) (by decide) Hist10x6Separated Hist10x6Degrees Hist10x6Weights (by have c:FeasibleCard 10 3 11 36356:=allTwelveRowTotals.2.2.2.2.1;exact c)
#print axioms Hist10x6Complete
theorem Hist11x6Complete:CompleteCatalog 11 3 12 Hist11x6:=
  exhaust 11 3 12 Hist11x6 (by decide) (by decide) Hist11x6Separated Hist11x6Degrees Hist11x6Weights (by have c:FeasibleCard 11 3 12 61832:=allTwelveRowTotals.2.2.2.2.2.1;exact c)
#print axioms Hist11x6Complete
theorem Hist8x8Complete:CompleteCatalog 8 4 10 Hist8x8:=
  exhaust 8 4 10 Hist8x8 (by decide) (by decide) Hist8x8Separated Hist8x8Degrees Hist8x8Weights (by have c:FeasibleCard 8 4 10 348391:=allTwelveRowTotals.2.2.2.2.2.2.1;exact c)
#print axioms Hist8x8Complete
theorem Hist10x8Complete:CompleteCatalog 10 4 12 Hist10x8:=
  exhaust 10 4 12 Hist10x8 (by decide) (by decide) Hist10x8Separated Hist10x8Degrees Hist10x8Weights (by have c:FeasibleCard 10 4 12 1492877:=allTwelveRowTotals.2.2.2.2.2.2.2.1;exact c)
#print axioms Hist10x8Complete
theorem totalRepresentativeCount:Hist6x6.length+Hist7x6.length+Hist8x6.length+Hist9x6.length+Hist10x6.length+Hist11x6.length+Hist8x8.length+Hist10x8.length=127:=by decide +kernel
#print axioms totalRepresentativeCount
end A5.FiniteCheck
