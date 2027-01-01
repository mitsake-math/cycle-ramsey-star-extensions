import A5FiniteGraphTests
namespace A5.FiniteCheck
open Components
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
def one(H:Host V)(g:BGraph V):Bool:=H.all.any fun a=>H.all.any fun b=>(arcs H g).all fun e=>
  decide ((e.1=a ∧ e.2=b) ∨ (e.1=b ∧ e.2=a))
theorem oneIff(H:Host V)(g:BGraph V):one H g=true ↔ Single (rel g):=by
  simp only [one,List.any_eq_true,List.all_eq_true,decide_eq_true_eq];constructor
  · rintro ⟨a,_,b,_,p⟩;exact ⟨a,b,fun i j e=>p (i,j) ((arcIff ..).mpr e)⟩
  · rintro ⟨a,b,p⟩;exact ⟨a,H.full a,b,H.full b,fun e h=>p e.1 e.2 ((arcIff ..).mp h)⟩
def bridge(H:Host V)(g:BGraph V):Bool:=(arcs H g).any fun e=>isBridge H g e.1 e.2
theorem bridgeCorrect(H:Host V)(g:BGraph V)(sg:Simple (rel g)):bridge H g=true ↔ HasBridge (rel g):=by
  simp only [bridge,List.any_eq_true];constructor
  · rintro ⟨⟨a,b⟩,_,h⟩;exact ⟨a,b,(isBridgeIff H g sg _ _).mp h⟩
  · rintro ⟨a,b,h⟩;exact ⟨(a,b),(arcIff ..).mpr h.1,(isBridgeIff H g sg _ _).mpr h⟩
def feasibleR(H:Host V)(g:BGraph V)(k:Nat):Bool:=decide (rank H g≤k-1) || ((rank H g==k) && bridge H g)
def middle(H:Host V)(g:BGraph V)(k:Nat):Bool:=decide (rank H g≤k-1) || ((rank H g==k) && bridge H g && (checkA H g k || checkB H g k))
def best(H:Host V)(g:BGraph V)(n k:Nat):Nat:=
  if (active H g).length+(n-1)≤H.all.length then k+2 else if middle H g k then k+1 else k
theorem bestCorrect(H:Host V)(g:BGraph V)(sg:Simple (rel g))(n k:Nat)(hk:3≤k):best H g n k=layerD H (rel g) n k:=by
  classical
  have a:=smallByKey H (rel g) (n-1)
  have md:middle H g k=true ↔ LowR H (rel g) k ∨ InSlot H (rel g) k:=by
    simp only [middle,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,rankCorrect H g sg,
      bridgeCorrect H g sg,checkAIff H g sg (by omega : 2≤k),checkBIff H g sg hk,LowR,InSlot,BridgedR]
  unfold best layerD;simp only [activeEq,a,md]
def score(H:Host V)(g:BGraph V)(n k:Nat):Option Nat:=
  if n%2=1 ∧ n<3*k then (if one H g then some (2*k) else none)
  else if feasibleR H g k then (if n%2=1 ∧ n=3*k ∧ one H g then some (2*k) else some (best H g n k)) else none
theorem scoreCorrect (H:Host V)(g:BGraph V)(sg:Simple (rel g)){n k:Nat}(hk:3≤k)(hn:2*k≤n)
    (ord:H.all.length=CriticalSize n k)(d:Nat):score H g n k=some d ↔ DegreeEvent (rel g) n k d:=by
  let G:=rel g
  have sf {m:Nat}(f:Feasible G n k)(q:Maximum G n (2*k) m):some m=some d ↔ DegreeEvent G n k d:=by
    constructor
    · intro e;cases e;exact ⟨f,q⟩
    · intro e;exact congrArg some (SingleCount.maxUnique q e.2)
  have no (f:¬Feasible G n k):(none:Option Nat)=some d ↔ DegreeEvent G n k d:=by
    constructor
    · intro e;cases e
    · intro e;exact False.elim (f e.1)
  have main:=HFS.mainUnconditional H sg hk hn ord
  unfold score
  by_cases below:n%2=1 ∧ n<3*k
  · rw [if_pos below];by_cases one':one H g=true
    · rw [if_pos one'];have s:=(oneIff ..).mp one';exact sf ((main.1 below).1.mpr s) ((main.1 below).2 s)
    · rw [if_neg one'];exact no (fun f=>one' ((oneIff ..).mpr ((main.1 below).1.mp f)))
  rw [if_neg below]
  have ok:feasibleR H g k=true ↔ Feasible G n k:=by
    rw [rankFeasibility H sg hk hn ord below]
    simp only [feasibleR,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,rankCorrect H g sg,bridgeCorrect H g sg,G]
  by_cases y:feasibleR H g k=true
  · rw [if_pos y];split
    next p=>exact sf (ok.mp y) ((main.2 below).2.1 ⟨p.1,p.2.1,(oneIff ..).mp p.2.2⟩)
    next p=>
      have ex:¬(n%2=1 ∧ n=3*k ∧ Single (rel g)):=fun z=>p ⟨z.1,z.2.1,(oneIff ..).mpr z.2.2⟩
      rw [bestCorrect H g sg n k hk];exact sf (ok.mp y) (numericalDegree H sg hk hn ord below ex (ok.mp y))
  · rw [if_neg y];exact no (fun f=>y (ok.mpr f))
#print axioms bestCorrect
#print axioms scoreCorrect
end A5.FiniteCheck
