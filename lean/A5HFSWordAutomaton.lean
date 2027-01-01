import A5HFSLastCase
namespace A5.HFS
namespace Align
abbrev T:=Fin 4
def a (x:T):Bool:=decide (x.val%2=1)
def b (x:T):Bool:=decide (2≤x.val)
def pop (x:T):Nat:=bit (a x)+bit (b x)
def ok (x y z:T):Bool:=legal3 (a x) (b x) (a y) (b y) (a z) (b z)
def cost (y z:T):Nat:=2-pop y-pop z
def wrong (p:Bool)(x:T):Bool:=if p then a x else b x
private def yes:Nat→Bool
  | 6 => true
  | 18 => true
  | 36 => true
  | 38 => true
  | 48 => true
  | 50 => true
  | 68 => true
  | 70 => true
  | 89 => true
  | 97 => true
  | 120 => true
  | 121 => true
  | 128 => true
  | 129 => true
  | 152 => true
  | 153 => true
  | 211 => true
  | 220 => true
  | 232 => true
  | 233 => true
  | 291 => true
  | 300 => true
  | 308 => true
  | 310 => true
  | _=>false
def good (x y:T)(k:Nat)(p bad:Bool):Bool:=yes (x.val+4*y.val+16*k+80*bit p+160*bit bad)
theorem seed:good 1 2 0 true false=true:=by decide
theorem step:∀x y z:T, ∀k:Fin 5, ∀p bad:Bool,
  good x y k.val p bad=true → ok x y z=true → k.val+cost y z≤4 →
    good y z (k.val+cost y z) (!p) (bad || wrong (!p) z)=true:=by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 8000000 in decide
theorem close:∀k:Fin 5,∀bad:Bool,good 1 2 k.val true bad=true → bad=false:=by decide

def mark (x y:Bool):T:=⟨code x y,by cases x <;> cases y <;> decide⟩
theorem decodes : ∀x y:Bool,a (mark x y)=x ∧ b (mark x y)=y:=by decide
theorem costDouble : ∀y z:T,(a y && a z)=false → (b y && b z)=false →
    cost y z+pop y+pop z=2:=by decide
theorem partialSumSuccPublic (d:Nat→Nat)(n:Nat):partialSum d (n+1)=partialSum d n+d n:=by
  have aux (l:List Nat)(z:Nat):(l++[z]).sum=l.sum+z:=by
    induction l with|nil=>simp|cons a l ih=>change a+(l++[z]).sum=a+l.sum+z;rw [ih];omega
  simp [partialSum,sumOn,List.range_succ,aux]
theorem integrate {N:Nat}(xs:Nat→T)(start:xs 0=1)(next:xs 1=2)(cy:xs N=1)(cy1:xs (N+1)=2)(even:N%2=0)
    (leg:∀i,i<N → ok (xs i) (xs (i+1)) (xs (i+2))=true)
    (budget:partialSum (fun i=>cost (xs (i+1)) (xs (i+2))) N≤4):
    ∀i,i<N → wrong (decide (i%2=1)) (xs i)=false:=by
  let v(i:Nat):=cost (xs (i+1)) (xs (i+2))
  let S:=partialSum v
  have advance(i:Nat):S (i+1)=S i+v i:=by
    change partialSum v (i+1)=_;exact partialSumSuccPublic v i
  have monot(i j:Nat)(h:i≤j):S i≤S j:=by
    induction j with
    | zero=>have e:i=0:=by omega
            exact e ▸ Nat.le_refl _
    | succ j ih=>
      by_cases e:i=j+1
      · exact e ▸ Nat.le_refl _
      · have hh:=ih (by omega);rw [advance];omega
  let accum:Nat→Bool:=fun n=>((List.range n).map (fun i=>wrong (decide ((i+2)%2=1)) (xs (i+2)))).any id
  have acc0:accum 0=false:=rfl
  have accstep(i:Nat):accum (i+1)=(accum i || wrong (decide ((i+2)%2=1)) (xs (i+2))):=by simp [accum,List.range_succ]
  have top:S N≤4:=budget
  have inv(i:Nat)(le:i≤N):good (xs i) (xs (i+1)) (S i) (decide ((i+1)%2=1)) (accum i)=true:=by
    induction i with
    | zero=>simpa [start,next,acc0] using seed
    | succ i ih=>
      have bd:=monot i N (by omega)
      have bd':=monot (i+1) N le
      have flip:(!(decide ((i+1)%2=1)))=decide ((i+2)%2=1):=by by_cases z:(i+1)%2=1 <;> simp [z] <;> omega
      have res:=step (xs i) (xs (i+1)) (xs (i+2)) ⟨S i,by omega⟩ _ _ (ih (by omega)) (leg i (by omega)) (by change S i+v i≤4;rw [←advance];omega)
      rw [flip] at res
      simpa only [advance,accstep,v] using res
  have endr:=inv N (Nat.le_refl _)
  rw [cy,cy1,show (decide ((N+1)%2=1))=true by simp;omega] at endr
  have cl:=close ⟨S N,by omega⟩ _ endr
  intro i lt
  by_cases zi:i=0
  · subst i;rw [start];decide
  by_cases oi:i=1
  · subst i;rw [next];decide
  by_cases fail:wrong (decide (i%2=1)) (xs i)=true
  · have y:=List.any_eq_true.mpr (show ∃j,j∈(List.range N) ∧ wrong (decide ((j+2)%2=1)) (xs (j+2))=true from ⟨i-2,List.mem_range.mpr (by omega),by rw [show i-2+2=i by omega];exact fail⟩)
    have bad:accum N=true:=by simpa [accum,List.any_map] using y
    rw [cl] at bad;contradiction
  · cases h:wrong (decide (i%2=1)) (xs i) <;> simp_all
#print axioms step
#print axioms integrate
end Align
end A5.HFS
