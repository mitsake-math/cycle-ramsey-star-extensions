import A5ColourWords
namespace A5.Interval
open ColourWords
def low :Hue→Bool | .red=>true | _=>false
def high :Hue→Bool | .blue=>false | _=>true
/-- A binary transition table indexed by remaining word length and state number. -/
abbrev Step:=Nat→Nat→Bool→Nat
def accepts (s:Step):(n:Nat)→(i:Nat)→List Bool→Bool
  | 0,i,[]=>decide (i=1)
  | n+1,i,b::c=>accepts s n (s (n+1) i b) c
  | _,_,_=>false
def interval (s:Step)(w:Nat):(n i j:Nat)→Nat
  | 0,i,j=>if i=1 ∧ j=1 then 1 else 0
  | n+1,i,j=>interval s w n (s (n+1) i false) (s (n+1) j false)+interval s w n (s (n+1) i true) (s (n+1) j true)+w*interval s w n (s (n+1) i false) (s (n+1) j true)
def term (s:Step)(w n i j:Nat)(c:List Hue):Nat:=if accepts s n i (c.map low) && accepts s n j (c.map high) then weight w c else 0
private theorem cat (a b:List Nat):(a++b).sum=a.sum+b.sum:=by induction a with|nil=>simp|cons x l h=>simp [h,Nat.add_assoc]
private theorem mulSum {A:Type}(L:List A)(f:A→Nat)(w:Nat):(L.map (fun x=>w*f x)).sum=w*(L.map f).sum:=by
  induction L with|nil=>simp|cons x l h=>simp [h,Nat.mul_add]
theorem sumIntervals (s:Step)(w n i j:Nat):((words n).map (term s w n i j)).sum=interval s w n i j:=by
  induction n generalizing i j with
  | zero=>by_cases a:i=1 <;> by_cases b:j=1 <;> simp [words,term,interval,accepts,weight,nWild,a,b]
  | succ n ih=>
    have red(c:List Hue):term s w (n+1) i j (.red::c)=term s w n (s (n+1) i true) (s (n+1) j true) c:=by simp [term,accepts,low,high,weight,nWild]
    have blue(c:List Hue):term s w (n+1) i j (.blue::c)=term s w n (s (n+1) i false) (s (n+1) j false) c:=by simp [term,accepts,low,high,weight,nWild]
    have wild(c:List Hue):term s w (n+1) i j (.wild::c)=w*term s w n (s (n+1) i false) (s (n+1) j true) c:=by
      unfold term;by_cases h:accepts s n (s (n+1) i false) (c.map low) && accepts s n (s (n+1) j true) (c.map high)
      · simp [accepts,low,high,weight,nWild,h,Nat.pow_succ,Nat.mul_comm]
      · simp [accepts,low,high,h]
    simp only [words,List.map_append,cat,List.map_map,Function.comp_def,red,blue,wild,mulSum,ih,interval];omega
theorem zeroLeft (s:Step)(dead:∀n b,s (n+1) 0 b=0)(w n j:Nat):interval s w n 0 j=0:=by
  induction n generalizing j with|zero=>simp [interval]|succ n ih=>simp [interval,dead,ih]
theorem zeroRight (s:Step)(dead:∀n b,s (n+1) 0 b=0)(w n i:Nat):interval s w n i 0=0:=by
  induction n generalizing i with|zero=>simp [interval]|succ n ih=>simp [interval,dead,ih]
structure Poly where
  c0:Nat
  c1:Nat
  c2:Nat
  c3:Nat
  c4:Nat
  deriving DecidableEq,Inhabited
def Poly.zero:Poly:=⟨0,0,0,0,0⟩
def Poly.unit:Poly:=⟨1,0,0,0,0⟩
def Poly.val (p:Poly)(w:Nat):Nat:=p.c0+w*(p.c1+w*(p.c2+w*(p.c3+w*p.c4)))
def Poly.join (a b c:Poly):Poly:=⟨a.c0+b.c0,a.c1+b.c1+c.c0,a.c2+b.c2+c.c1,a.c3+b.c3+c.c2,a.c4+b.c4+c.c3⟩
theorem Poly.recur (a b c:Poly)(w:Nat)(cap:c.c4=0):
    (Poly.join a b c).val w=a.val w+b.val w+w*c.val w:=by
  simp only [Poly.val,Poly.join,cap,Nat.mul_zero,Nat.add_zero,Nat.mul_add];omega
#print axioms sumIntervals
#print axioms Poly.recur
end A5.Interval
