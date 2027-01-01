import A5SectorCoverage
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
def flipped {u:List V}(t:Tmpl u):Tmpl u where
  red:=t.blue
  blue:=t.red
  sr:=t.sb
  sb:=t.sr
  lr:=t.lb
  lb:=t.lr
  covers x y mx my ne:=(t.covers x y mx my ne).symm
omit [DecidableEq V] in
theorem flipTwice {u:List V}(t:Tmpl u):flipped (flipped t)=t:=Tmpl.ext rfl rfl
omit [DecidableEq V] in
theorem flipWt {u:List V}(t:Tmpl u)(w:Nat):wt w (flipped t)=wt w t:=by
  have h:(flipped t).wild=t.wild:=by funext x y;apply propext;exact and_comm
  exact congrArg (fun G=>w^edgeCount G u) h
noncomputable def allS (H:Host V){n k:Nat}(sz:H.all.length=(n-1)+(k-1)):List (Tmpl H.all):=
  let L:=allOne H (n:=n) (k:=k) sz
  if n=2*k then L++L.map flipped else L
def sFactor (n k:Nat):Nat:=if n=2*k then 2 else 1
theorem allSIff (H:Host V){n k:Nat}(sz:H.all.length=(n-1)+(k-1))(x:V)(t:Tmpl H.all):
    t∈allS H (n:=n) (k:=k) sz ↔ Nonempty (Large t.red t.blue n k) ∨ (n=2*k ∧ Nonempty (Large t.blue t.red n k)):=by
  have rev:t∈(allOne H (n:=n) (k:=k) sz).map flipped ↔ Nonempty (Large t.blue t.red n k):=by
    constructor
    · intro m;obtain ⟨v,h,rfl⟩:=List.mem_map.mp m;exact (allOneIff H sz x v).mp h
    · intro h;exact List.mem_map.mpr ⟨flipped t,(allOneIff H sz x _).mpr h,flipTwice t⟩
  by_cases eq:n=2*k
  · unfold allS;rw [if_pos eq,List.mem_append,allOneIff H sz x t,rev];exact or_congr Iff.rfl ⟨fun h=>⟨eq,h⟩,fun h=>h.2⟩
  · unfold allS;rw [if_neg eq,allOneIff H sz x t];simp [eq]
theorem allSND (H:Host V){n k:Nat}(sz:H.all.length=(n-1)+(k-1))(room:(k-1)+4≤n-1)(pos:0<k-1)(x:V):
    (allS H (n:=n) (k:=k) sz).Nodup:=by
  have base:=allOneND H sz room pos x
  unfold allS;split
  · apply List.pairwise_append.mpr;refine ⟨base,mapDistinct (fun a b e=>(flipTwice a).symm.trans ((congrArg flipped e).trans (flipTwice b))) base,?_⟩
    intro t mt v mv eq;obtain ⟨c,mc,rfl⟩:=List.mem_map.mp mv;subst t
    obtain ⟨a⟩:=(allOneIff H sz x c).mp mc;obtain ⟨b⟩:=(allOneIff H sz x (flipped c)).mp mt
    exact largeOrientationUnique (oldOfLocal H c) a b room
  · exact base
theorem allSSum (H:Host V){n k:Nat}(sz:H.all.length=(n-1)+(k-1))(w:Nat):
    ((allS H (n:=n) (k:=k) sz).map (wt w)).sum=sFactor n k*binom H.all.length (k-1)*fixedFormula (n-1) (k-1) w:=by
  unfold allS sFactor;split
  · rw [List.map_append,cartCat,List.map_map]
    change ((allOne H (n:=n) (k:=k) sz).map (wt w)).sum+((allOne H sz).map (fun t=>wt w (flipped t))).sum=_
    simp only [flipWt,allOneSum,if_pos ‹n=2*k›];rw [Nat.mul_assoc];omega
  · simp [allOneSum,if_neg ‹¬n=2*k›]
/-- Nonexceptional S-sector: true weighted labeled sum, no duplicate partitions or colour orientations. -/
theorem sSectorPolynomial (H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(away:¬(n=6 ∧ k=3))
    (sz:H.all.length=(n-1)+(k-1))(w:Nat):
    let L:=allS H (n:=n) (k:=k) sz
    L.Nodup ∧ (∀t,t∈L ↔ Nonempty (Large t.red t.blue n k) ∨ (n=2*k ∧ Nonempty (Large t.blue t.red n k))) ∧
    (L.map (wt w)).sum=sFactor n k*binom H.all.length (k-1)*fixedFormula (n-1) (k-1) w:=by
  have hpos:0<H.all.length:=by omega
  obtain ⟨x,_⟩:=List.exists_mem_of_length_pos hpos
  exact ⟨allSND H sz (by omega) (by omega) x,allSIff H sz x,allSSum H sz w⟩
#print axioms sSectorPolynomial
end A5.Components
