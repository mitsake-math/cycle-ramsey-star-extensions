import A5OrdinaryMachine
namespace A5.Interval
def span (n:Nat):Nat:=2^n
def top (n:Nat):Nat:=2^(span n)-1
def ordinal:List Bool→Nat
  | []=>0
  | b::l=>if b then span l.length+ordinal l else ordinal l
theorem ordinalSmall (l:List Bool):ordinal l<span l.length:=by
  induction l with
  | nil=>decide
  | cons b l ih=>
    have e:span (l.length+1)=span l.length*2:=Nat.pow_succ ..
    cases b <;> simp [ordinal,e] <;> omega
def stackBits (n low high:Nat):Nat:=(high <<< span n)+low
theorem stackSmall {n a b:Nat}(ha:a<2^(span n))(hb:b<2^(span n)):stackBits n a b<2^(span (n+1)):=by
  have e:span (n+1)=span n+span n:=by simp [span,Nat.pow_succ,Nat.mul_two]
  have p:0<2^(span n):=Nat.two_pow_pos _
  rw [stackBits,Nat.shiftLeft_eq,e,Nat.pow_add];have h:=Nat.mul_le_mul_right (2^(span n)) (show b+1≤2^(span n) by omega)
  rw [Nat.add_mul,Nat.one_mul] at h;omega
theorem stackHit {n a b:Nat}(ha:a<2^(span n))(x:Bool)(l:List Bool)(le:l.length=n):
    (stackBits n a b).testBit (ordinal (x::l))=(if x then b.testBit (ordinal l) else a.testBit (ordinal l)):=by
  have bound:=ordinalSmall l;rw [le] at bound
  rw [stackBits,Nat.shiftLeft_eq,Nat.mul_comm,Nat.testBit_two_pow_mul_add _ ha]
  cases x <;> simp [ordinal,le,bound,show ¬span n+ordinal l<span n by omega,show span n+ordinal l-span n=ordinal l by omega]
def table (s:Step):(n i:Nat)→Nat
  | 0,i=>if i=1 then 1 else 0
  | n+1,i=>stackBits n (table s n (s (n+1) i false)) (table s n (s (n+1) i true))
theorem tableBound (s:Step)(n i:Nat):table s n i<2^(span n):=by
  induction n generalizing i with|zero=>by_cases e:i=1 <;> simp [table,span,e]|succ n ih=>exact stackSmall (ih _) (ih _)
theorem tableHit (s:Step)(l:List Bool)(i:Nat):(table s l.length i).testBit (ordinal l)=accepts s l.length i l:=by
  induction l generalizing i with
  | nil=>by_cases e:i=1 <;> simp [table,ordinal,accepts,e]
  | cons b l ih=>rw [List.length_cons,table,stackHit (tableBound ..) _ _ rfl];cases b <;> simp [accepts,ih]
def column:(n j:Nat)→Nat
  | 0,_=>0
  | n+1,0=>stackBits n 0 (top n)
  | n+1,j+1=>let prev:=column n j;stackBits n prev prev
theorem columnBound (n j:Nat):column n j<2^(span n):=by
  induction n generalizing j with
  | zero=>simp [column,span]
  | succ n ih=>cases j with
    | zero=>apply stackSmall (Nat.two_pow_pos _);unfold top;have p:=Nat.two_pow_pos (span n);omega
    | succ j=>exact stackSmall (ih j) (ih j)
theorem columnHit (l:List Bool)(j:Nat):(column l.length j).testBit (ordinal l)=l[j]?.getD false:=by
  induction l generalizing j with
  | nil=>simp [column,ordinal]
  | cons b l ih=>cases j with
    | zero=>rw [List.length_cons,column,stackHit (Nat.two_pow_pos _) _ _ rfl];cases b <;> simp [top,ordinalSmall]
    | succ j=>rw [List.length_cons,column,stackHit (columnBound ..) _ _ rfl];cases b <;> simp [ih]
#print axioms tableHit
#print axioms columnHit
end A5.Interval
