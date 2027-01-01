import A5TruthSemantics
namespace A5.Interval
def matchAll (n:Nat)(b:Bool):List Nat→Nat
  | []=>top n
  | j::l=>(if b then column n j else top n ^^^ column n j) &&& matchAll n b l
def legalMask (n:Nat)(cl:List Nat):Nat:=top n ^^^ (matchAll n true cl ||| matchAll n false cl)
def cnf (n:Nat):List (List Nat)→Nat
  | []=>top n
  | c::cs=>legalMask n c &&& cnf n cs
def monoBits (word:List Bool)(b:Bool)(c:List Nat):Bool:=c.all (fun j=>word[j]?.getD false==b)
def legal (word:List Bool)(c:List Nat):Bool:= !(monoBits word true c || monoBits word false c)
theorem topHit (word:List Bool):(top word.length).testBit (ordinal word)=true:=by simp [top,ordinalSmall]
theorem matchHit (word:List Bool)(b:Bool)(c:List Nat):
    (matchAll word.length b c).testBit (ordinal word)=monoBits word b c:=by
  induction c with
  | nil=>simp [matchAll,monoBits,topHit]
  | cons j c ih=>cases b <;> simp [matchAll,topHit,ih,columnHit,monoBits]
theorem cnfHit (word:List Bool)(cs:List (List Nat)):
    (cnf word.length cs).testBit (ordinal word)=cs.all (legal word):=by
  induction cs with|nil=>simp [cnf,topHit]|cons c l ih=>simp [cnf,legalMask,matchHit,topHit,legal,ih]
#print axioms cnfHit
end A5.Interval
