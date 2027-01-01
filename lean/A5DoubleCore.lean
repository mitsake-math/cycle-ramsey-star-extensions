import A5TwoMarks
namespace A5.Components
open ColourWords
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem nonRedSub {u:List V}(nd:u.Nodup)(t:Tmpl u)(l:List (V×V))(sub:l⊆edges u):
    nonRed (encode l t.red t.blue)=(l.filter (fun e=>flagEdge t.blue e.1 e.2)).length:=by
  classical
  have per (e:V×V)(m:e∈edges u):((tint (t.red e.1 e.2) (t.blue e.1 e.2))!=Hue.red)=flagEdge t.blue e.1 e.2:=by
    have inside:=keyMem m
    rcases t.covers _ _ inside.1 inside.2 (keyNe nd m) with rr|bb
    · by_cases b:t.blue e.1 e.2 <;> simp [tint,flagEdge,rr,b]
    · by_cases r:t.red e.1 e.2 <;> simp [tint,flagEdge,bb,r]
  induction l with
  | nil=>rfl
  | cons e l ih=>
    have h:=per e (sub (List.mem_cons_self ..))
    have z:=ih (fun _ m=>sub (List.mem_cons_of_mem _ m))
    simp only [nonRed,encode,List.map_cons,List.filter_cons,h] at z ⊢;cases flagEdge t.blue e.1 e.2 <;> simp [z]
omit [DecidableEq V] in
theorem splitCounts {a:V}{l:List V}(nd:(a::l).Nodup)(t:Tmpl (a::l)):
    nonRed ((writeCode t).take l.length)=degOn t.blue a l ∧ nonRed ((writeCode t).drop l.length)=edgeCount t.blue l:=by
  let star:=l.map (a,·)
  have lstar:(encode star t.red t.blue).length=l.length:=by simp [star,encode]
  have eq:writeCode t=encode star t.red t.blue++encode (edges l) t.red t.blue:=by simp [writeCode,encode,edges,star]
  rw [eq,←lstar,List.take_left,List.drop_left]
  have sub:star⊆edges (a::l):=by intro x h;exact List.mem_append_left _ h
  have tail:edges l⊆edges (a::l):=by intro x h;exact List.mem_append_right _ h
  rw [nonRedSub nd t _ sub,nonRedSub nd t _ tail,countEdgeKeys]
  refine ⟨?_,rfl⟩
  unfold star degOn
  generalize t.blue=G
  clear eq lstar sub tail nd t
  induction l with|nil=>rfl|cons x l ih=>cases k:flagEdge G a x <;> simp [List.filter_cons,k,ih]
omit [DecidableEq V] in
private theorem twoLift {a:V}{l:List V}{c:List Hue}(hc:c∈twoWords l.length (edges l).length):c∈words (edges (a::l)).length:=(memWords ..).mpr (by simpa [edges] using ((twoMem ..).mp hc).1)
noncomputable def doubles (a:V)(l:List V)(nd:(a::l).Nodup):List (Tmpl (a::l)):=
  (twoWords l.length (edges l).length).attach.map (fun c=>decode nd (twoLift c.property))
theorem doublesIff {a:V}{l:List V}(nd:(a::l).Nodup)(t:Tmpl (a::l)):t∈doubles a l nd ↔ degOn t.blue a l=1 ∧ edgeCount t.blue l=1:=by
  have e:=splitCounts nd t
  constructor
  · intro h;obtain ⟨c,_,d⟩:=List.mem_map.mp h;have k:=congrArg writeCode d
    change writeCode (decode nd (twoLift c.property))=writeCode t at k
    rw [writeDecode] at k
    have z:=((twoMem ..).mp c.property).2;rw [k,e.1,e.2] at z;exact z
  · rintro ⟨f,g⟩;have m:writeCode t∈twoWords l.length (edges l).length:=(twoMem ..).mpr ⟨by simp [writeCode,encode,edges],e.1.trans f,e.2.trans g⟩
    exact List.mem_map.mpr ⟨⟨_,m⟩,List.mem_attach ..,decodeWrite nd t⟩
theorem doublesND {a:V}{l:List V}(nd:(a::l).Nodup):(doubles a l nd).Nodup:=by
  apply mapDistinct
  · intro c d eq;apply Subtype.ext;have h:=congrArg writeCode eq;exact (writeDecode nd (twoLift c.property)).symm.trans (h.trans (writeDecode nd (twoLift d.property)))
  · let l':=twoWords l.length (edges l).length
    have p:List.Pairwise (fun x y:{c // c∈l'}=>x.val≠y.val) l'.attach:=List.pairwise_map.mp (by simpa [l'] using twoND l.length (edges l).length:(l'.attach.map Subtype.val).Nodup)
    exact p.imp (fun ne e=>ne (congrArg Subtype.val e))
theorem doublesSum {a:V}{l:List V}(nd:(a::l).Nodup)(w:Nat):((doubles a l nd).map (wt w)).sum=((1+w)*l.length)*((1+w)*pairsN l.length):=by
  unfold doubles;rw [List.map_map]
  let W:=twoWords l.length (edges l).length
  have e:(W.attach.map (fun c=>wt w (decode nd (twoLift c.property))))=W.map (weight w):=by
    apply Eq.trans (b:=W.attach.map (fun c=>weight w c.val))
    · apply List.map_inj_left.mpr;intro c _;have z:=weighCode nd (decode nd (twoLift c.property)) w
      rw [writeDecode] at z;exact z.symm
    · simp
  change (W.attach.map (fun c=>wt w (decode nd (twoLift c.property)))).sum=_
  rw [e];unfold W;rw [twoSum,edgeLength]
#print axioms doublesIff
#print axioms doublesND
#print axioms doublesSum
end A5.Components
