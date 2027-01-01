import A5BooleanGraphWord
import A5LoopCoverageDefs
namespace A5.Interval.Seven
theorem stampHit (l:List Nat)(j:Nat):(stamp l).testBit j=true ↔ j∈l:=by
  induction l with
  | nil=>simp [stamp]
  | cons a l ih=>rw [stamp,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons];exact or_congr eq_comm Iff.rfl
theorem sameMono (word:List Bool)(colour:Bool){x y:List Nat}(sig:stamp x=stamp y):monoBits word colour x=monoBits word colour y:=by
  apply Bool.eq_iff_iff.mpr
  simp only [monoBits,List.all_eq_true];constructor
  · intro h i mi;apply h i;exact (stampHit x i).mp (sig ▸ (stampHit y i).mpr mi)
  · intro h i mi;apply h i;exact (stampHit y i).mp (sig ▸ (stampHit x i).mpr mi)
theorem sameLegal (word:List Bool){x y:List Nat}(sig:stamp x=stamp y):legal word x=legal word y:=by rw [legal,legal,sameMono word true sig,sameMono word false sig]
theorem legalIff (word:List Bool)(len:word.length=21)(h:Hex)(nd:(vertices h).Nodup):legal word (slots h)=true ↔
    ¬hexEdges (graphAt true word) h ∧ ¬hexEdges (graphAt false word) h:=by
  have r:=slotsMono word len true h nd
  have b:=slotsMono word len false h nd
  rw [←r,←b];unfold legal;cases monoBits word true (slots h) <;> cases monoBits word false (slots h) <;> simp
theorem catalogueAccept (rep:∀h:Hex,(vertices h).Nodup→stamp (slots (chosen h))=stamp (slots h))(word:List Bool)(len:word.length=21):
    clauses.all (legal word)=true ↔ ordinaryOK pairs word:=by
  constructor
  · intro h
    have any (v:Hex)(nd:(vertices v).Nodup):legal word (slots v)=true:=by
      have yes:=List.all_eq_true.mp h (slots (chosen v)) (List.mem_map.mpr ⟨chosen v,chosenMem v,rfl⟩);rw [sameLegal word (rep v nd)] at yes;exact yes
    constructor
    · intro c;obtain ⟨k,nd,red⟩:=(hexWitness _).mp c;exact ((legalIff word len k nd).mp (any k nd)).1 red
    · intro c;obtain ⟨k,nd,blue⟩:=(hexWitness _).mp c;exact ((legalIff word len k nd).mp (any k nd)).2 blue
  · intro safe;apply List.all_eq_true.mpr;intro c mc;obtain ⟨h,mh,rfl⟩:=List.mem_map.mp mc;have nd:=loopValid h mh
    apply (legalIff word len h nd).mpr
    exact ⟨fun red=>safe.1 ((hexWitness _).mpr ⟨h,nd,red⟩),fun blue=>safe.2 ((hexWitness _).mpr ⟨h,nd,blue⟩)⟩
theorem ordinaryBridge (rep:∀h:Hex,(vertices h).Nodup→stamp (slots (chosen h))=stamp (slots h))(tableOK:table step 21 1=cnf 21 clauses)
    (word:List Bool)(le:word.length=21):accepts step 21 1 word=true ↔ ordinaryOK pairs word:=by
  have t:=tableHit step word 1;rw [le,tableOK] at t
  have c:=cnfHit word clauses;rw [le] at c
  exact (show accepts step 21 1 word=clauses.all (legal word) from t.symm.trans c).symm ▸ catalogueAccept rep word le
#print axioms ordinaryBridge
end A5.Interval.Seven
