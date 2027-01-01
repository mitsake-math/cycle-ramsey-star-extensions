import A5OrdinaryMachine
namespace A5.Interval.Seven
open A5.Interval
def rows1:Array Nat:=#[0x10030060000000000000040080300000000000000200c010000000000000010040080000000000000000100400000000000000400801]
def values1:Array Poly:=#[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨2,1,0,0,0⟩]
def lev1:Level:=⟨6,rowBlock rows1,fun i=>(values1[i]?).getD Poly.zero⟩
end A5.Interval.Seven
