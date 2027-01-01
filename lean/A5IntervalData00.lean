import A5OrdinaryMachine
namespace A5.Interval.Seven
open A5.Interval
def rows0:Array Nat:=#[0x801]
def values0:Array Poly:=#[⟨1,0,0,0,0⟩]
def lev0:Level:=⟨1,rowBlock rows0,fun i=>(values0[i]?).getD Poly.zero⟩
end A5.Interval.Seven
