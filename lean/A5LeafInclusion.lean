import A5LeafDifferences
namespace A5.Components
open TCount
def intSum : Nat→(Nat→Int)→Int
  | 0,_=>0
  | j+1,f=>intSum j f+f j
theorem headSum(j:Nat)(f:Nat→Int):intSum (j+1) f=f 0+intSum j (fun i=>f (i+1)):=by
  induction j with
  | zero=>simp [intSum]
  | succ j ih=>simp only [intSum] at ih ⊢;omega
theorem addSum(j:Nat)(f g:Nat→Int):intSum j (fun a=>f a+g a)=intSum j f+intSum j g:=by
  induction j with|zero=>rfl|succ j ih=>simp only [intSum,ih];omega
theorem negSum(j:Nat)(f:Nat→Int):intSum j (fun a=> -f a)= -intSum j f:=by
  induction j with|zero=>rfl|succ j ih=>simp only [intSum,ih];omega
def binTransform(j:Nat)(g:Nat→Int):Int:=intSum (j+1) (fun a=>(binom j a:Int)*g a)
theorem binStep(t:Nat)(g:Nat→Int):
    binTransform (t+1) g=binTransform t g+binTransform t (fun a=>g (a+1)):=by
  let F:=fun a=>(binom t a:Int)*g (a+1)
  let K:=fun a=>(binom t (a+1):Int)*g (a+1)
  have tail:intSum (t+1) K=intSum t K:=by
    simp only [intSum,K,binomDrop t (t+1) (by omega),Int.ofNat_zero,Int.zero_mul,Int.add_zero]
  have old:=headSum t (fun a=>(binom t a:Int)*g a)
  have base:binTransform t g=g 0+intSum t K:=by simpa [binTransform,K] using old
  have newer:=headSum (t+1) (fun a=>(binom (t+1) a:Int)*g a)
  have up:(fun i=>(binom (t+1) (i+1):Int)*g (i+1))=(fun i=>F i+K i):=by
    funext i;simp [F,K,binom,Int.add_mul]
  change _= _ at newer;rw [up,addSum,tail] at newer
  change intSum (t+1+1) _=_
  change _=binTransform t g+intSum (t+1) F
  simp only [binomZero,Int.ofNat_one,Int.one_mul] at newer
  rw [base,newer];omega
theorem binNeg(t:Nat)(g:Nat→Int):binTransform t (fun i=> -g i)= -binTransform t g:=by
  unfold binTransform;simp only [Int.mul_neg];apply negSum
def ieSign(i:Nat):Int:=(-1:Int)^i
theorem ieSignNext(i:Nat):ieSign (i+1)= -ieSign i:=by simp [ieSign,Int.pow_succ]
theorem diffBin(f:Nat→Int)(t i:Nat):diffTable f t i=binTransform t (fun a=>ieSign a*f (i+a)):=by
  induction t generalizing i with
  | zero=>simp [diffTable,binTransform,intSum,binom,ieSign]
  | succ t ih=>
    rw [diffTable,ih,ih,binStep]
    have eq:(fun a=>ieSign (a+1)*f (i+(a+1)))=(fun a=> -(ieSign a*f (i+1+a))):=by
      funext a;simp [ieSignNext,show i+(a+1)=i+1+a by omega,Int.neg_mul]
    rw [eq,binNeg];omega
/-- The inclusion-exclusion sum for ordinary connected labelled graphs with a leaf; i=0 is the total and i=n contributes zero. -/
theorem leafInclusion {V:Type}[DecidableEq V](U:List V)(nd:U.Nodup)(lg:3≤U.length):
    (countS (allGraphs U nd) (fun G=>ConnectedOn G U ∧ ∃x,x∈U ∧ LeafAt G x):Int)=
    (ordinaryC U.length:Int)-intSum (U.length+1) (fun i=>(binom U.length i:Int)*(((-1:Int)^i)*((U.length-i)^i*ordinaryC (U.length-i):Nat))) :=by
  rw [leafUnionCount U nd lg,diffBin];simp [binTransform,ieSign,fixedLeafNumber]
#print axioms leafInclusion
end A5.Components
