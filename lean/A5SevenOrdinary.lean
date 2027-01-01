import A5BAllPrefixes
import A5TruthActual
import A5PrefixSound
import A5LoopCoverage
namespace A5.Interval.Seven
theorem ordinaryMachine (c:List Bool)(len:c.length=21):accepts step 21 1 c=true ↔ ordinaryOK pairs c:=by
  have p:=prefixMachine (fun a b d e f g h=>by
    let prefix7:=[a,b,d,e,f,g,h]
    have z:=anyPrefix a b d e f g h
    exact (tg14 (advance step prefix7 21 1) z.1).trans z.2) c len
  rw [p];exact catalogueAccept represent c len
#print axioms ordinaryMachine
end A5.Interval.Seven
