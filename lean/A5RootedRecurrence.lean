import A5ComponentFibers
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
private theorem attachND {A:Type}{L:List A}(h:L.Nodup):L.attach.Nodup:=by
  have q:List.Pairwise (fun x y:{a // a∈L} => x.val≠y.val) L.attach:=List.pairwise_map.mp (by simpa using h : (L.attach.map Subtype.val).Nodup)
  exact q.imp (fun ne e=>ne (congrArg Subtype.val e))
theorem decomposition {a:V}{l:List V}(nd:(a::l).Nodup):
    ((keysOf a l).attach.flatMap (cell nd)).Perm (allT (a::l) nd):=by
  classical
  have dd:((keysOf a l).attach.flatMap (cell nd)).Nodup:=by
    refine List.pairwise_flatMap.mpr ⟨fun X _=>cellND X,?_⟩
    refine (attachND (keysND nd)).imp (fun ne x mx y my eq=>ne ?_)
    exact Subtype.ext ((cellIff.mp mx).symm.trans (eq ▸ cellIff.mp my))
  have left:((keysOf a l).attach.flatMap (cell nd))⊆allT (a::l) nd:=fun {_} _=>allMem _ _
  have right:allT (a::l) nd⊆((keysOf a l).attach.flatMap (cell nd)):=by
    intro t _;let X:Key a l:=⟨blockOf t a,keyIff.mpr (rootKey t)⟩
    exact List.mem_flatMap.mpr ⟨X,List.mem_attach ..,cellIff.mpr rfl⟩
  exact permSameLength dd left (Nat.le_antisymm (size_le dd left) (size_le (allND nd) right))
private theorem addS (x y:List Nat):(x++y).sum=x.sum+y.sum:=by induction x with|nil=>simp|cons a l ih=>simp [ih,Nat.add_assoc]
private theorem flatS {A B:Type}(L:List A)(f:A→List B)(v:B→Nat):
    ((L.flatMap f).map v).sum=(L.map (fun x=>((f x).map v).sum)).sum:=by
  induction L with|nil=>rfl|cons a l ih=>simp [addS,ih]
private theorem mulS {A:Type}(L:List A)(f:A→Nat)(c:Nat): (L.map (fun x=>c*f x)).sum=c*(L.map f).sum:=by
  induction L with|nil=>simp|cons a l ih=>simp [ih,Nat.mul_add]
private theorem permS {A:Type}{x y:List A}(p:x.Perm y)(f:A→Nat):(x.map f).sum=(y.map f).sum:=by
  induction p with|nil=>rfl|cons a _ ih=>simp [ih]|swap a b l=>simp [Nat.add_left_comm]|trans _ _ h j=>exact h.trans j
noncomputable def connectedWeight (a:V)(u:List V)(nd:u.Nodup)(w:Nat):Nat:=((connL a u nd).map (wt w)).sum
theorem cellWeight {a:V}{l:List V}(nd:(a::l).Nodup)(X:Key a l)(w:Nat):
    ((cell nd X).map (wt w)).sum=connectedWeight a X.val (insideND X nd) w * (2+w)^pairsN (rest (a::l) X.val).length:=by
  let R:=allT _ (outsideND X nd)
  have per (L:Tmpl X.val):((R.map (join (incl X) L)).map (wt w)).sum= (2+w)^pairsN (rest (a::l) X.val).length * wt w L:=by
    rw [List.map_map];change (R.map (fun t=>wt w (join (incl X) L t))).sum=_
    have e: (fun t=>wt w (join (incl X) L t))=(fun t=>wt w L * wt w t):=funext (fun r=>joinWeight (incl X) (anchoredCanonical nd (valid X)) L r w)
    rw [e,mulS];unfold R;rw [allWeight,Nat.mul_comm]
  unfold cell;rw [flatS];change ((connL a X.val _).map (fun L=>((R.map (join (incl X) L)).map (wt w)).sum)).sum=_
  simp only [per,mulS];exact Nat.mul_comm ..
theorem rootedRecurrence {a:V}{l:List V}(nd:(a::l).Nodup)(w:Nat):
    (2+w)^pairsN (a::l).length=((keysOf a l).attach.map (fun X=>connectedWeight a X.val (insideND X nd) w * (2+w)^pairsN (rest (a::l) X.val).length)).sum:=by
  have h:=(permS (decomposition nd) (wt w)).symm
  rw [allWeight,flatS] at h;simpa only [cellWeight] using h
#print axioms decomposition
#print axioms cellWeight
#print axioms rootedRecurrence
end A5.Components
