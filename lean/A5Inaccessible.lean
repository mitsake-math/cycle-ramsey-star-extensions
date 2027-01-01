import A5PointedCores
namespace A5.Components
open ColourWords CrossRows
variable {V:Type} [DecidableEq V]
def starRow (u:List V)(z x i:V):Hue:=if x∈u ∧ i=z then .red else .blue
def starDecor {roots u:List V}(z:{v // v∈roots})(t:Tmpl u):Decor roots u where
  t:=t
  g:=starRow u z.val
  support x i h:=by
    by_cases k:x∈u ∧ i=z.val
    · exact ⟨k.1,k.2 ▸ z.property⟩
    · exact False.elim (h (by simp [starRow,k]))
  compatible x y i j hi hj _:=by
    have h (v r:V)(ne:starRow u z.val v r≠.blue):r=z.val:=by
      apply Classical.byContradiction;intro e;exact ne (by simp [starRow,e])
    exact (h _ _ hi).trans (h _ _ hj).symm
def absent {roots u:List V}(d:Decor roots u)(z:V):Prop:=∀x,x∈u→d.g x z=.red
theorem starIff {roots u:List V}(z:{v // v∈roots})(d:Decor roots u):absent d z.val ↔ d=starDecor z d.t:=by
  constructor
  · intro h;apply Decor.ext (A:=d) (B:=starDecor z d.t) rfl;funext x i;change d.g x i=starRow u z.val x i
    by_cases mx:x∈u
    · by_cases e:i=z.val
      · subst i;simpa [starRow,mx] using h x mx
      · have no:d.g x i=.blue:=Classical.byContradiction (fun ne=>e (d.compatible x x i z.val ne (by rw [h x mx];decide) .refl))
        simp [starRow,e,no]
    · have no:d.g x i=.blue:=Classical.byContradiction (fun ne=>mx (d.support x i ne).1)
      simp [starRow,mx,no]
  · intro e;intro x mx;have f:=congrArg (fun c:Decor roots u=>c.g x z.val) e;simpa [starDecor,starRow,mx] using f
omit [DecidableEq V] in
theorem absentUnique {roots u:List V}{d:Decor roots u}{z y:V}(x:V)(mx:x∈u)(a:absent d z)(b:absent d y):z=y:=
  d.compatible x x z y (by rw [a x mx];decide) (by rw [b x mx];decide) .refl
theorem starSelf {roots u:List V}(z:{v // v∈roots})(t:Tmpl u):absent (starDecor z t) z.val:=fun x mx=>by simp [starDecor,starRow,mx]
theorem starWeight {roots u:List V}(z:{v // v∈roots})(t:Tmpl u)(w:Nat):
    decoWt w (starDecor z t)=wt w t:=by
  have z0(r:V):nWild (u.map (fun x=>starRow u z.val x r))=0:=by
    simp [nWild];intro x _;unfold starRow;split <;> decide
  have val:count roots u (starRow u z.val)=0:=by
    unfold count;simp only [z0];have zL(l:List V):(l.map (fun _=>0)).sum=0:=by induction l with|nil=>rfl|cons x l ih=>simp [ih]
    exact zL roots
  change wt w t*w^count roots u (starRow u z.val)=wt w t;simp [val]
theorem starListIff {roots u:List V}(z:{v // v∈roots})(nu:u.Nodup)(d:Decor roots u):
    d∈(allT u nu).map (starDecor z) ↔ absent d z.val:=by
  constructor
  · intro h;obtain ⟨c,_,rfl⟩:=List.mem_map.mp h;exact starSelf z c
  · intro h;exact List.mem_map.mpr ⟨d.t,allMem nu d.t,((starIff z d).mp h).symm⟩
theorem starListND {roots u:List V}(z:{v // v∈roots})(nu:u.Nodup):((allT u nu).map (starDecor z)).Nodup:=
  mapDistinct (fun _ _ e=>congrArg Decor.t e) (allND nu)
theorem starListSum {roots u:List V}(z:{v // v∈roots})(nu:u.Nodup)(w:Nat):(((allT u nu).map (starDecor z)).map (decoWt w)).sum=free u.length w:=by
  rw [List.map_map];change ((allT u nu).map (fun t=>decoWt w (starDecor z t))).sum=_
  simp only [starWeight];exact allWeight nu w
#print axioms starIff
#print axioms absentUnique
#print axioms starListSum
end A5.Components
