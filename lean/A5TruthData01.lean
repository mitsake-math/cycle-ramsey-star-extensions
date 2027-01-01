import A5TruthRecurrence
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def truth1p0:Array Nat:=#[0x0,0x1,0x2,0x3]
def truth1page:Nat→Array Nat
  | 0=>truth1p0
  | _=>#[]
def truth1:TruthLev:=⟨4,fun i=>((truth1page (i/32))[i%32]?).getD 0⟩
end A5.Interval.Seven
