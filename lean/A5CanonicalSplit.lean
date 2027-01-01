import A5LargeCountingBridge
import A5OrientationUniqueness
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
abbrev CutKey (H:Host V)(m:Nat):={X // X∈subs H.all m}
def paperSplit (H:Host V){q m:Nat}(size:H.all.length=q+m)(X:CutKey H m):Split V q m:=by
  let r:=rest H.all X.val
  have canonical:=subsCanonical H.nd X.property
  have len:=cutLength H.all (fun x=>decide (x∈X.val))
  have sz:=(subsSound X.property).2
  have c:H.all.filter (fun x=> !decide (x∈X.val))=r:=by simp [r,rest]
  rw [canonical,c,sz,size] at len
  exact ⟨r,X.val,by omega,sz,H.nd.sublist List.filter_sublist,(subsSound X.property).1.nodup H.nd,fun x=>by
    have e:x∈r ↔ x∉X.val:=by rw [restIff];simp [H.full]
    rw [e];simp⟩
-- Avoid exposing the construction's proof fields when rewriting its sides.
theorem paperU (H:Host V){q m:Nat}(size:H.all.length=q+m)(X:CutKey H m):(paperSplit H size X).u=rest H.all X.val:=rfl
theorem paperX (H:Host V){q m:Nat}(size:H.all.length=q+m)(X:CutKey H m):(paperSplit H size X).x=X.val:=rfl
theorem cutPerm (H:Host V){q m:Nat}(sz:H.all.length=q+m)(X:CutKey H m):((paperSplit H sz X).u++(paperSplit H sz X).x).Perm H.all:=by
  have e:=List.filter_append_perm (fun x=>decide (x∈X.val)) H.all
  rw [subsCanonical H.nd X.property] at e
  have p:(X.val++rest H.all X.val).Perm H.all:=by simpa [rest] using e
  exact List.perm_append_comm.trans p
def apartSplit {q m:Nat}(p:Split V q m):Apart p.u p.x:=fun x mx my=>(p.mem x).mp my mx
omit [DecidableEq V] in
theorem oldOfLocal (H:Host V)(t:Tmpl H.all):Old t.wild t.red t.blue:=⟨t.sr,t.sb,fun x y=>t.covers x y (H.full x) (H.full y),fun _ _=>Iff.rfl⟩
noncomputable def oneSlice (H:Host V){q m:Nat}(sz:H.all.length=q+m)(X:CutKey H m):List (Tmpl H.all):=
  let p:=paperSplit H sz X
  (fixedTemplates (apartSplit p) p.nu p.nx).map (reorder (cutPerm H sz X))
theorem sliceIff (H:Host V){q m:Nat}(sz:H.all.length=q+m)(X:CutKey H m)(x:V)(t:Tmpl H.all):
    t∈oneSlice H sz X ↔ largeHere (paperSplit H sz X) t.red t.blue:=by
  let p:=paperSplit H sz X
  let perm:=cutPerm H sz X
  constructor
  · intro mem;obtain ⟨o,h,rfl⟩:=List.mem_map.mp mem
    exact (fullLargeIff p x o).mp ((fixedTemplatesIff (apartSplit p) p.nu p.nx o).mp h)
  · intro h;let o:=reorder perm.symm t
    have g:fullAllowed p.u p.x o:=(fullLargeIff p x o).mpr h
    exact List.mem_map.mpr ⟨o,(fixedTemplatesIff (apartSplit p) p.nu p.nx o).mpr g,Tmpl.ext rfl rfl⟩
theorem sliceND (H:Host V){q m:Nat}(sz:H.all.length=q+m)(X:CutKey H m)(pos:0<m):(oneSlice H sz X).Nodup:=by
  let p:=paperSplit H sz X;obtain ⟨x,mx⟩:=List.exists_mem_of_length_pos (l:=p.x) (by rw [p.lx];exact pos)
  apply mapDistinct _ (fixedTemplatesND (apartSplit p) p.nu p.nx x mx);intro t s e
  exact Tmpl.ext (congrArg (fun c:Tmpl H.all=>c.red) e) (congrArg (fun c:Tmpl H.all=>c.blue) e)
def fixedFormula (q m w:Nat):Nat:=(1+(1+w)*pairsN q)*decoratedScalar q w m+q*(((1+w)*(q-1))*((1+w)*pairsN (q-1))*free m w)
theorem sliceWeight (H:Host V){q m:Nat}(sz:H.all.length=q+m)(X:CutKey H m)(w:Nat):
    ((oneSlice H sz X).map (wt w)).sum=fixedFormula q m w:=by
  let p:=paperSplit H sz X;unfold oneSlice;rw [List.map_map]
  change ((fixedTemplates (apartSplit p) p.nu p.nx).map (fun t=>wt w (reorder (cutPerm H sz X) t))).sum=_
  simp only [reorderWt,fixedTemplatesSum,(paperSplit H sz X).lu,(paperSplit H sz X).lx];rfl
#print axioms sliceIff
#print axioms sliceND
#print axioms sliceWeight
end A5.Components
