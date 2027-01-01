import A5IntervalSound
namespace A5.Interval
/-- Rows are fixed-width integers, for data size only. All certificates are rechecked. -/
abbrev Row:=Nat
def Row.lo (r:Row):Nat:=r%2048
def Row.hi (r:Row):Nat:=(r>>>11)%2048
def Row.pol (r:Row):Nat:=(r>>>22)%256
def Row.a (r:Row):Nat:=(r>>>30)%131072
def Row.b (r:Row):Nat:=(r>>>47)%131072
def Row.c (r:Row):Nat:=(r>>>64)%131072
structure Level where
  size:Nat
  row:Nat→Row
  poly:Nat→Poly
def levelPoly (L:Level)(i:Nat):Poly:=L.poly (Row.pol (L.row i))
def Good (s:Step)(n:Nat)(L:Level):Prop:=∀i,i<L.size→∀w,interval s w n (Row.lo (L.row i)) (Row.hi (L.row i))=(levelPoly L i).val w
def validChild (L:Level)(i j idx:Nat):Bool:=i==0 || j==0 || (decide (idx<L.size) && Row.lo (L.row idx)==i && Row.hi (L.row idx)==j)
def subPoly (L:Level)(i j idx:Nat):Poly:=if i=0 ∨ j=0 then Poly.zero else levelPoly L idx
theorem subCorrect {s:Step}(dead:∀j b,s (j+1) 0 b=0){L:Level}{n:Nat}(good:Good s n L){i j idx:Nat}(v:validChild L i j idx=true)(w:Nat):
    interval s w n i j=(subPoly L i j idx).val w:=by
  by_cases z:i=0 ∨ j=0
  · rw [subPoly,if_pos z];rcases z with rfl|rfl <;> simp [zeroLeft s dead,zeroRight s dead,Poly.zero,Poly.val]
  · have ni:i≠0:=fun h=>z (.inl h);have nj:j≠0:=fun h=>z (.inr h)
    have h:idx<L.size ∧ Row.lo (L.row idx)=i ∧ Row.hi (L.row idx)=j:=by simpa [validChild,ni,nj,and_assoc] using v
    rw [subPoly,if_neg z,←h.2.1,←h.2.2];exact good idx h.1 w
def check (s:Step)(n:Nat)(prev curr:Level)(k:Nat):Bool:=
  let row:=curr.row k
  let i:=Row.lo row;let j:=Row.hi row
  let i0:=s (n+1) i false;let i1:=s (n+1) i true
  let j0:=s (n+1) j false;let j1:=s (n+1) j true
  let a:=subPoly prev i0 j0 (Row.a row)
  let b:=subPoly prev i1 j1 (Row.b row)
  let c:=subPoly prev i0 j1 (Row.c row)
  validChild prev i0 j0 (Row.a row) && validChild prev i1 j1 (Row.b row) && validChild prev i0 j1 (Row.c row) &&
    decide (c.c4=0) && decide (Poly.join a b c=levelPoly curr k)
theorem propagate {s:Step}(dead:∀j b,s (j+1) 0 b=0){n:Nat}{prev curr:Level}(prior:Good s n prev)(all:∀k,k<curr.size→check s n prev curr k=true):Good s (n+1) curr:=by
  intro k hk w
  let r:=curr.row k;let i:=Row.lo r;let j:=Row.hi r
  let i0:=s (n+1) i false;let i1:=s (n+1) i true;let j0:=s (n+1) j false;let j1:=s (n+1) j true
  let a:=subPoly prev i0 j0 (Row.a r);let b:=subPoly prev i1 j1 (Row.b r);let c:=subPoly prev i0 j1 (Row.c r)
  have h:=all k hk
  change (validChild prev i0 j0 (Row.a r) && validChild prev i1 j1 (Row.b r) && validChild prev i0 j1 (Row.c r) && decide (c.c4=0) && decide (Poly.join a b c=levelPoly curr k))=true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨va,vb⟩,vc⟩,last⟩,poly⟩:=h
  change interval s w n i0 j0 + interval s w n i1 j1 + w*interval s w n i0 j1=_
  rw [←poly,Poly.recur _ _ _ _ last]
  rw [subCorrect dead prior va w,subCorrect dead prior vb w,subCorrect dead prior vc w]
def rangeOK (f:Nat→Bool)(start count:Nat):Bool:=(List.range count).all (fun k=>f (start+k))
theorem rangeSound {f:Nat→Bool}{start count:Nat}(h:rangeOK f start count=true)(i:Nat)(lo:start≤i)(hi:i<start+count):f i=true:=by
  have p:=(List.all_eq_true.mp h) (i-start) (List.mem_range.mpr (by omega));simpa [show start+(i-start)=i by omega] using p
#print axioms propagate
end A5.Interval
