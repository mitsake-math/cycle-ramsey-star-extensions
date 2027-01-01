import A5C6CatalogSound
import A5BlockSemantics
namespace A5.Interval.Seven
open A5.Interval
theorem getPrefix {c:List Bool}(len:c.length=21):∃a b d e f g h:Bool,∃t:List Bool,c=[a,b,d,e,f,g,h]++t ∧ t.length=14:=by
  cases c with|nil=>simp at len|cons a c=>
  cases c with|nil=>simp at len|cons b c=>
  cases c with|nil=>simp at len|cons d c=>
  cases c with|nil=>simp at len|cons e c=>
  cases c with|nil=>simp at len|cons f c=>
  cases c with|nil=>simp at len|cons g c=>
  cases c with|nil=>simp at len|cons h t=>
  refine ⟨a,b,d,e,f,g,h,t,rfl,?_⟩;simp at len;omega
theorem prefixMachine
    (pOK:∀a b d e f g h:Bool,let p:=[a,b,d,e,f,g,h];table step 14 (advance step p 21 1)=cnfBlock 14 p clauses)
    (c:List Bool)(len:c.length=21):accepts step 21 1 c=clauses.all (legal c):=by
  obtain ⟨a,b,d,e,f,g,h,t,rfl,n⟩:=getPrefix len
  let p:=[a,b,d,e,f,g,h]
  have k:p.length+t.length=21:=by change 7+t.length=21;omega
  have ac:=acceptsAppend step p t 1;rw [k,n] at ac
  have th:=tableHit step t (advance step p 21 1);rw [n,pOK a b d e f g h] at th
  have cv:=blockHit p t clauses;rw [n] at cv
  exact ac.trans (th.symm.trans cv)
#print axioms prefixMachine
end A5.Interval.Seven
