import A5TruthRecurrence
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def truth2p0:Array Nat:=#[0x0,0x1,0x2,0x3,0x4,0x5,0x7,0x8,0xa,0xc,0xe,0xf]
def truth2page:Nat→Array Nat
  | 0=>truth2p0
  | _=>#[]
def truth2:TruthLev:=⟨12,fun i=>((truth2page (i/32))[i%32]?).getD 0⟩
end A5.Interval.Seven
