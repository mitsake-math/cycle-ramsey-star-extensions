import A5OrdinaryMachine
namespace A5.Interval.Seven
open A5.Interval
def pageFast20_0:Array Nat:=#[0x8000c0000010040080002000500018000100400070002000200400801]
def pageFast20top:Array (Array Nat):=#[pageFast20_0]
def pageFast20 (i:Nat):Nat:=((( pageFast20top[i>>>4]?).getD #[])[i&&&15]?).getD 0
def weightFast20_0:Array Poly:=#[⟨4472,8200,4110,400,0⟩,⟨17052,44720,38950,12330,850⟩]
def weightFast20top:Array (Array Poly):=#[weightFast20_0]
def weightFast20 (i:Nat):Poly:=((( weightFast20top[i>>>4]?).getD #[])[i&&&15]?).getD Poly.zero
def lev20:Level:=⟨3,fun i=>((pageFast20 (i>>>7)) >>> (81*(i&&&127)))&&&0x1ffffffffffffffffffff,weightFast20⟩
end A5.Interval.Seven
