import A5OrdinaryMachine
namespace A5.Interval.Seven
open A5.Interval
def pageFast19_0:Array Nat:=#[0x180006000680802004000b8002c0032020080200018001400040200600c000a0009000380802006000d0004000380c0100200098000c002c020100080048000400100100600400220001000a00002002000f0000000540c00801]
def pageFast19top:Array (Array Nat):=#[pageFast19_0]
def pageFast19 (i:Nat):Nat:=((( pageFast19top[i>>>4]?).getD #[])[i&&&15]?).getD 0
def weightFast19_0:Array Poly:=#[⟨332,350,76,0,0⟩,⟨2236,3934,1880,162,0⟩,⟨7980,19230,15252,4372,288⟩,⟨9072,23254,19764,6078,400⟩]
def weightFast19top:Array (Array Poly):=#[weightFast19_0]
def weightFast19 (i:Nat):Poly:=((( weightFast19top[i>>>4]?).getD #[])[i&&&15]?).getD Poly.zero
def lev19:Level:=⟨9,fun i=>((pageFast19 (i>>>7)) >>> (81*(i&&&127)))&&&0x1ffffffffffffffffffff,weightFast19⟩
end A5.Interval.Seven
