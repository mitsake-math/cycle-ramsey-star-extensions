import A5TruthRecurrence
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def truth0p0:Array Nat:=#[0x0,0x1]
def truth0page:Nat→Array Nat
  | 0=>truth0p0
  | _=>#[]
def truth0:TruthLev:=⟨2,fun i=>((truth0page (i/32))[i%32]?).getD 0⟩
end A5.Interval.Seven
