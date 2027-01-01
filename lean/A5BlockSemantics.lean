import A5MaskFormula
namespace A5.Interval
def advance(s:Step):(p:List Bool)→(n i:Nat)→Nat
  | [],_,i=>i
  | b::p,n,i=>advance s p n.pred (s n i b)
theorem acceptsAppend (s:Step)(p l:List Bool)(i:Nat):
    accepts s (p.length+l.length) i (p++l)=accepts s l.length (advance s p (p.length+l.length) i) l:=by
  induction p generalizing i with
  | nil=>simp [advance]
  | cons b p ih=>
    simp only [List.length_cons,List.cons_append,show p.length+1+l.length=(p.length+l.length)+1 by omega,accepts,advance,Nat.pred_succ,ih]
def bcolumn(n:Nat)(p:List Bool)(j:Nat):Nat:=
  if j<p.length then if p[j]?.getD false then top n else 0 else column n (j-p.length)
theorem bcolumnHit(p l:List Bool)(j:Nat):
    (bcolumn l.length p j).testBit (ordinal l)=(p++l)[j]?.getD false:=by
  by_cases h:j<p.length
  · rw [List.getElem?_append_left h];rw [bcolumn,if_pos h];cases e:p[j]?.getD false <;> simp [topHit]
  · simp [bcolumn,h,List.getElem?_append_right (Nat.le_of_not_gt h),columnHit]
def monoBlock(n:Nat)(p:List Bool)(b:Bool):List Nat→Nat
  | []=>top n
  | j::js=>(if b then bcolumn n p j else top n ^^^ bcolumn n p j) &&& monoBlock n p b js
def legalBlock(n:Nat)(p:List Bool)(js:List Nat):Nat:=top n ^^^ (monoBlock n p true js ||| monoBlock n p false js)
def cnfBlock(n:Nat)(p:List Bool):List (List Nat)→Nat
  | []=>top n
  | c::cs=>legalBlock n p c &&& cnfBlock n p cs
theorem monoBlockHit(p l:List Bool)(b:Bool)(c:List Nat):(monoBlock l.length p b c).testBit (ordinal l)=monoBits (p++l) b c:=by
  induction c with
  | nil=>simp [monoBlock,monoBits,topHit]
  | cons j c ih=>cases b <;> simp [monoBlock,monoBits,topHit,bcolumnHit,ih]
theorem blockHit(p l:List Bool)(cs:List (List Nat)):(cnfBlock l.length p cs).testBit (ordinal l)=cs.all (legal (p++l)):=by
  induction cs with|nil=>simp [cnfBlock,topHit]|cons c cs ih=>simp [cnfBlock,legalBlock,topHit,monoBlockHit,legal,ih]
#print axioms blockHit
end A5.Interval
