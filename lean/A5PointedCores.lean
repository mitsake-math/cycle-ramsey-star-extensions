import A5DoubleCore
namespace A5.Components
open ColourWords TCount
variable {V:Type} [DecidableEq V]
def reorder {u v:List V}(p:u.Perm v)(t:Tmpl u):Tmpl v where
  red:=t.red
  blue:=t.blue
  sr:=t.sr
  sb:=t.sb
  lr x y e:=⟨p.subset (t.lr x y e).1,p.subset (t.lr x y e).2⟩
  lb x y e:=⟨p.subset (t.lb x y e).1,p.subset (t.lb x y e).2⟩
  covers x y mx my e:=t.covers x y (p.symm.subset mx) (p.symm.subset my) e
omit [DecidableEq V] in
theorem reorderBack {u v:List V}(p:u.Perm v)(t:Tmpl u):reorder p.symm (reorder p t)=t:=Tmpl.ext rfl rfl
omit [DecidableEq V] in
theorem reorderWt {u v:List V}(p:u.Perm v)(t:Tmpl u)(w:Nat):wt w (reorder p t)=wt w t:=
  congrArg (w^·) (edgesPerm t.wild t.wildSimple p).symm
noncomputable def pointed {r:List V}(nr:r.Nodup)(z:{v // v∈r}):List (Tmpl r):=
  let p:=List.perm_cons_erase z.property
  (doubles z.val (r.erase z.val) (p.nodup nr)).map (reorder p.symm)
def twoBlue {r:List V}(t:Tmpl r)(z:V):Prop:=degOn t.blue z (r.erase z)=1 ∧ edgeCount t.blue (r.erase z)=1
theorem pointedIff {r:List V}(nr:r.Nodup)(z:{v // v∈r})(t:Tmpl r): t∈pointed nr z ↔ twoBlue t z.val:=by
  let p:=List.perm_cons_erase z.property
  constructor
  · intro m;obtain ⟨c,mc,rfl⟩:=List.mem_map.mp m;exact (doublesIff (p.nodup nr) c).mp mc
  · intro h;exact List.mem_map.mpr ⟨reorder p t,(doublesIff (p.nodup nr) _).mpr h,reorderBack p t⟩
theorem pointedND {r:List V}(nr:r.Nodup)(z:{v // v∈r}):(pointed nr z).Nodup:=by
  let p:=List.perm_cons_erase z.property;apply mapDistinct _ (doublesND (p.nodup nr));intro x y e
  exact Tmpl.ext (congrArg (fun c:Tmpl r=>c.red) e) (congrArg (fun c:Tmpl r=>c.blue) e)
theorem pointedSum {r:List V}(nr:r.Nodup)(z:{v // v∈r})(w:Nat):
    ((pointed nr z).map (wt w)).sum=((1+w)*(r.length-1))*((1+w)*pairsN (r.length-1)):=by
  let p:=List.perm_cons_erase z.property;unfold pointed;rw [List.map_map]
  change ((doubles z.val (r.erase z.val) _).map (fun t=>wt w (reorder p.symm t))).sum=_
  simp only [reorderWt,doublesSum,List.length_erase_of_mem z.property]
theorem twoBlueSize {r:List V}{t:Tmpl r}{z:V}(mz:z∈r)(h:twoBlue t z):
    edgeCount t.blue r=2:=by
  rw [edgesPerm t.blue t.sb (List.perm_cons_erase mz)];change degOn t.blue z (r.erase z)+edgeCount t.blue (r.erase z)=2;rw [h.1,h.2]
#print axioms pointedIff
#print axioms pointedSum
end A5.Components
