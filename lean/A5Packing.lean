import A5PenModel
namespace A5.Pen.Pack
abbrev E:=Nat×Nat
abbrev truth (p:Graph Nat) (e:E):=p e.1 e.2
inductive Bin where
  | absent (e:E)
  | one (e:E)
  | excl (e f:E)
  deriving DecidableEq
def entries:Bin→List E
  | .absent e=>[e]
  | .one e=>[e]
  | .excl e f=>[e,f]
def bound:Bin→Nat
  | .absent _=>0
  | .one _=>1
  | .excl _ _=>1
def good (p:Graph Nat):Bin→Prop
  | .absent e=>¬truth p e
  | .one _=>True
  | .excl e f=>truth p e → truth p f → False
theorem entryBound (p:Graph Nat) (b:Bin) (ok:good p b):count p (entries b)≤bound b:=by
  classical
  cases b with
  | absent e=>
    change ¬p e.1 e.2 at ok
    simp [entries,bound,count,sumOn,flagEdge,ok]
  | one e=>by_cases h:p e.1 e.2 <;> simp [entries,bound,count,sumOn,flagEdge,h]
  | excl e f=>
    change p e.1 e.2 → p f.1 f.2 → False at ok
    by_cases a:p e.1 e.2 <;> by_cases b:p f.1 f.2 <;> simp_all [entries,bound,count,sumOn,flagEdge]
def Valid (p:Graph Nat):List Bin→Prop
  | []=>True
  | b::bs=>good p b ∧ Valid p bs
theorem score (p:Graph Nat) (l:List Bin) (h:Valid p l) :
    count p (l.flatMap entries)≤(l.map bound).sum:=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons b l ih=>
    have hb:=entryBound p b h.1
    have hl:=ih h.2
    change count p (entries b++l.flatMap entries)≤bound b+(l.map bound).sum
    have eq:count p (entries b++l.flatMap entries)=count p (entries b)+count p (l.flatMap entries):=by
      unfold count sumOn;rw [List.map_append,addSumList]
    rw [eq];omega
theorem contradiction {n:Nat} {p:Graph Nat} (h:Data n p) (l:List Bin)
    (ok:Valid p l) (perm:(l.flatMap entries).Perm (pairs (List.range n)))
    (budget:4*(l.map bound).sum≤(n-1)*(n-1)+4):False:=by
  have eq:count p (l.flatMap entries)=count p (pairs (List.range n)):=sumPerm perm _
  have s:=score p l ok;rw [eq] at s
  have d:=h.dense;omega
end A5.Pen.Pack

