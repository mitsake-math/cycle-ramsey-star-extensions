import A5FreeTemplates
namespace A5.ColourWords
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem filterEncode (l:List (V×V))(F R B:Graph V)(wild:∀i j,F i j ↔ R i j ∧ B i j):
  nWild (encode l R B)=(l.filter (fun e=>flagEdge F e.1 e.2)).length:=by
  classical
  induction l with
  | nil=>rfl
  | cons e l ih=>
    change ((tint (R e.1 e.2) (B e.1 e.2)::encode l R B).filter (·==.wild)).length=_
    change ((encode l R B).filter (·==.wild)).length=_ at ih
    by_cases r:R e.1 e.2 <;> by_cases b:B e.1 e.2 <;> have t:=wild e.1 e.2 <;> simp_all [List.filter_cons,tint,flagEdge]
omit [DecidableEq V] in
theorem countEdgeKeys (l:List V)(F:Graph V):((edges l).filter (fun e=>flagEdge F e.1 e.2)).length=edgeCount F l:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have m: ((l.map (a,·)).filter (fun e=>flagEdge F e.1 e.2)).length=(l.filter (flagEdge F a)).length:=by
      clear ih
      induction l with
      | nil=>rfl
      | cons x l sub=>
        cases h:flagEdge F a x <;> simp [List.filter_cons,h,sub]
    rw [edges,List.filter_append,List.length_append,m,ih,edgeCount]
theorem actualWeight (H:Host V){c:List Hue}(m:c∈words (edges H.all).length):
    weight w c=w^(edgeCount (fromWild (edges H.all) c) H.all):=by
  let L:=edges H.all
  have o:=isTemplate H m
  have eq:=encodeOfCode (keys H.nd) ((memWords ..).mp m)
  have count:=filterEncode L _ _ _ o.2.2.2
  rw [eq,countEdgeKeys] at count
  exact congrArg (fun n=>w^n) count
noncomputable def actual (H:Host V)(w:Nat)(c:List Hue):Nat:=w^(edgeCount (fromWild (edges H.all) c) H.all)
theorem freeTemplateWeight (H:Host V)(w:Nat):
    ((words (edges H.all).length).map (actual H w)).sum=(2+w)^(pairsN H.all.length):=by
  have m: (words (edges H.all).length).map (actual H w)=(words (edges H.all).length).map (weight w):=by
    apply List.map_inj_left.mpr;intro c h;exact (actualWeight H h).symm
  rw [m,wordsWeight,edgeLength]
#print axioms templateToWords
#print axioms isTemplate
#print axioms freeTemplateWeight
end A5.ColourWords
