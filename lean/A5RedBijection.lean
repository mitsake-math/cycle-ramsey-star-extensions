import A5RedWeight
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
structure Pieces (a:V)(l:List V) where
  X:List V
  valid:X∈anchored a l (X.length-1)
  left:Tmpl X
  right:Tmpl (rest (a::l) X)
  connected:∀x,x∈X→Walk left.red a x
def Pieces.incl {a:V}{l:List V}(d:Pieces a l):d.X⊆a::l:=(anchoredSize d.valid).2.2.subset
noncomputable def take {a:V}{l:List V}(t:Tmpl (a::l)):Pieces a l where
  X:=blockOf t a
  valid:=rootKey t
  left:=t.restrict (blockOf t a) (fun x m=>((blockMem t a x).mp m).1)
  right:=t.restrict _ (fun _ m=>(restIff.mp m).1)
  connected _ m:=blockRootConnected t (List.mem_cons_self ..) m
def combine {a:V}{l:List V}(p:Pieces a l):Tmpl (a::l):=join p.incl p.left p.right
theorem combineTake {a:V}{l:List V}(t:Tmpl (a::l)):combine (take t)=t:=splitInverse t a
theorem Pieces.ext {a:V}{l:List V}{p q:Pieces a l}(x:p.X=q.X)(lr:p.left.red=q.left.red)(lb:p.left.blue=q.left.blue)
    (rr:p.right.red=q.right.red)(rb:p.right.blue=q.right.blue):p=q:=by
  cases p with|mk X v L R c=>cases q with|mk Y w M N d=>
    change X=Y at x;subst Y
    have ll:L=M:=Tmpl.ext lr lb;have r:R=N:=Tmpl.ext rr rb;subst M;subst N;rfl
theorem takeCombine {a:V}{l:List V}(nd:(a::l).Nodup)(p:Pieces a l):take (combine p)=p:=by
  have can:=anchoredCanonical nd p.valid
  have key:(take (combine p)).X=p.X:=joinedKey p.incl can (anchoredSize p.valid).2.1 p.left p.right p.connected
  have left:=leftInverse p.incl p.left p.right
  have right:=rightInverse p.incl p.left p.right
  apply Pieces.ext key
  · change OnSet (combine p).red (take (combine p)).X=_;rw [key];exact congrArg Tmpl.red left
  · change OnSet (combine p).blue (take (combine p)).X=_;rw [key];exact congrArg Tmpl.blue left
  · change OnSet (combine p).red (rest (a::l) (take (combine p)).X)=_;rw [key];exact congrArg Tmpl.red right
  · change OnSet (combine p).blue (rest (a::l) (take (combine p)).X)=_;rw [key];exact congrArg Tmpl.blue right
theorem weightPreserved {a:V}{l:List V}(nd:(a::l).Nodup)(w:Nat)(p:Pieces a l):wt w (combine p)=wt w p.left*wt w p.right:=
  joinWeight p.incl (anchoredCanonical nd p.valid) p.left p.right w
#print axioms takeCombine
#print axioms combineTake
#print axioms weightPreserved
end A5.Components
