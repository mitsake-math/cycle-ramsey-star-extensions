import A5ThinCore
namespace A5.Components
open ColourWords
variable {V:Type} [DecidableEq V]
private theorem lift {n:Nat}{c:List Hue}(hc:c∈coreWords n):c∈words n:=(memWords ..).mpr ((coreMem ..).mp hc).1
noncomputable def cores (u:List V)(nd:u.Nodup):List (Tmpl u):=(coreWords (edges u).length).attach.map (fun c=>decode nd (lift c.property))
theorem coresIff {u:List V}(nd:u.Nodup)(t:Tmpl u):t∈cores u nd ↔ edgeCount t.blue u≤1:=by
  constructor
  · intro h;obtain ⟨c,_,rfl⟩:=List.mem_map.mp h
    rw [←nonRedCode nd,writeDecode];exact ((coreMem ..).mp c.property).2
  · intro h;have m:writeCode t∈coreWords (edges u).length:=(coreMem ..).mpr ⟨(memWords ..).mp (written t),by rw [nonRedCode nd];exact h⟩
    exact List.mem_map.mpr ⟨⟨_,m⟩,List.mem_attach ..,decodeWrite nd t⟩
theorem coresND {u:List V}(nd:u.Nodup):(cores u nd).Nodup:=by
  apply mapDistinct
  · intro c d eq;apply Subtype.ext;have h:=congrArg writeCode eq;exact (writeDecode nd (lift c.property)).symm.trans (h.trans (writeDecode nd (lift d.property)))
  · let l:=coreWords (edges u).length
    have p:List.Pairwise (fun x y:{c // c∈l}=>x.val≠y.val) l.attach:=List.pairwise_map.mp (by simpa [l] using coreNoDup (edges u).length:(l.attach.map Subtype.val).Nodup)
    exact p.imp (fun ne e=>ne (congrArg Subtype.val e))
theorem coresSum {u:List V}(nd:u.Nodup)(w:Nat):((cores u nd).map (wt w)).sum=1+(1+w)*pairsN u.length:=by
  unfold cores;rw [List.map_map]
  have e:((coreWords (edges u).length).attach.map (fun c=>wt w (decode nd (lift c.property))))=(coreWords (edges u).length).map (weight w):=by
    apply Eq.trans (b:=(coreWords (edges u).length).attach.map (fun c=>weight w c.val))
    · apply List.map_inj_left.mpr;intro c _;have z:=weighCode nd (decode nd (lift c.property)) w
      rw [writeDecode] at z;exact z.symm
    · simp
  change ((coreWords (edges u).length).attach.map (fun c=>wt w (decode nd (lift c.property)))).sum=_
  rw [e,coreSum,edgeLength]
#print axioms coresIff
#print axioms coresND
#print axioms coresSum
end A5.Components
