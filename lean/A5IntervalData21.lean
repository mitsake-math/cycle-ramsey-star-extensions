import A5OrdinaryMachine
namespace A5.Interval.Seven
open A5.Interval
def pageFast21_0:Array Nat:=#[0x10000000080000801]
def pageFast21top:Array (Array Nat):=#[pageFast21_0]
def pageFast21 (i:Nat):Nat:=((( pageFast21top[i>>>4]?).getD #[])[i&&&15]?).getD 0
def weightFast21_0:Array Poly:=#[⟨34104,93912,86100,28770,2100⟩]
def weightFast21top:Array (Array Poly):=#[weightFast21_0]
def weightFast21 (i:Nat):Poly:=((( weightFast21top[i>>>4]?).getD #[])[i&&&15]?).getD Poly.zero
def lev21:Level:=⟨1,fun i=>((pageFast21 (i>>>7)) >>> (81*(i&&&127)))&&&0x1ffffffffffffffffffff,weightFast21⟩
end A5.Interval.Seven
