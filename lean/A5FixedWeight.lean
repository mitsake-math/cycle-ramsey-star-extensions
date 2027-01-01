import A5FullInverse
namespace A5.Components
open ColourWords CrossRows
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem fullCrossWild {r u:List V}(a:Apart r u)(p:Fixed r u){x i:V}(mx:x∈u)(mi:i∈r):
    (fullTemplate a p).wild i x ↔ p.2.g x i=.wild:=by
  let t:=fullTemplate a p
  have red:t.red x i↔p.2.g x i≠.blue:=readCross a p.1.lr p.2.t.lr p.2.g (·≠Hue.blue) mx mi
  have blue:t.blue x i↔p.2.g x i≠.red:=readCross a p.1.lb p.2.t.lb p.2.g (·≠Hue.red) mx mi
  have sym:t.wild i x ↔ t.wild x i:=⟨t.wildSimple.2 i x,t.wildSimple.2 x i⟩
  change t.wild i x ↔ _;rw [sym];change (t.red x i ∧ t.blue x i) ↔ _;rw [red,blue];cases p.2.g x i <;> simp
omit [DecidableEq V] in
theorem countOn (l:List V)(g:V→Hue)(b:V→Bool)(eq:∀x,x∈l→ ((g x)==.wild)=b x):
    (l.filter b).length=nWild (l.map g):=by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    have a:=eq x (List.mem_cons_self ..);have q:=ih (fun y my=>eq y (List.mem_cons_of_mem _ my))
    simp only [nWild,List.map_cons,List.filter_cons,a] at q ⊢;cases b x <;> simp [q]
omit [DecidableEq V] in
theorem sumMapped (l:List V)(f:V→Nat):sumOn l f=(l.map f).sum:=by induction l with|nil=>rfl|cons x l ih=>simp [sumOn,ih]
omit [DecidableEq V] in
theorem fullWt {r u:List V}(a:Apart r u)(p:Fixed r u)(w:Nat):
    wt w (fullTemplate a p)=fixedWeight w p:=by
  classical
  let t:=fullTemplate a p
  have inner:edgeCount t.wild r=edgeCount p.1.wild r:=(restrictCount t (leftIncl r u)).symm.trans (congrArg (fun c:Tmpl r=>edgeCount c.wild r) (getCore a p))
  have outer:edgeCount t.wild u=edgeCount p.2.t.wild u:=(restrictCount t (rightIncl r u)).symm.trans (congrArg (fun c:Tmpl u=>edgeCount c.wild u) (getSide a p))
  have cr:sumOn r (fun i=>degOn t.wild i u)=count r u p.2.g:=by
    rw [sumMapped];apply congrArg List.sum;apply List.map_inj_left.mpr;intro i mi
    apply countOn;intro x mx
    have h:=fullCrossWild a p mx mi
    change ((p.2.g x i)==Hue.wild)=decide (t.wild i x)
    by_cases g:p.2.g x i=.wild
    · have e:t.wild i x:=h.mpr g;simp [g,e]
    · have e:¬t.wild i x:=fun z=>g (h.mp z);simp [g,e]
  have eq:=edgesAppend t.wild r u;rw [inner,outer,cr] at eq
  change w^(edgeCount t.wild (r++u))=w^(edgeCount p.1.wild r)*(w^(edgeCount p.2.t.wild u)*w^(count r u p.2.g))
  rw [eq,Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
theorem fixedTemplatesSum {r u:List V}(a:Apart r u)(nr:r.Nodup)(nu:u.Nodup)(w:Nat):
    ((fixedTemplates a nr nu).map (wt w)).sum=
    (1+(1+w)*pairsN r.length)*decoratedScalar r.length w u.length+
    r.length*(((1+w)*(r.length-1))*((1+w)*pairsN (r.length-1))*free u.length w):=by
  unfold fixedTemplates;rw [List.map_map];change ((fixedAll nr nu).map (fun p=>wt w (fullTemplate a p))).sum=_
  simp only [fullWt];exact fixedSum nr nu w
#print axioms fullWt
#print axioms fixedTemplatesSum
end A5.Components
