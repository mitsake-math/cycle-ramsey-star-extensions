import A5MatchingReindex
namespace A5.Equality
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V W:Type} [DecidableEq V] [DecidableEq W] {F R B:Graph V} {D:Graph W}{k:Nat}
def Outer₁ (M:MatchingSlots F k)(x:V):Prop:=∃i:Fin k,i.val≠0 ∧ x=M.left i
def Pair₀ (M:MatchingSlots F k)(x y:V):Prop:=∃i:Fin k,i.val=0 ∧ Pair (M.left i) (M.right i) x y
def R₁ (M:MatchingSlots F k):Graph V:=fun x y=>x≠y ∧ ((¬Outer₁ M x ∧ ¬Outer₁ M y) ∨ mate M x y)
def B₁ (M:MatchingSlots F k):Graph V:=fun x y=>x≠y ∧ (Outer₁ M x ∨ Outer₁ M y ∨ Pair₀ M x y)
def Outer₂ (M:MatchingSlots F 3)(x:V):Prop:=endpoint M 2 x
def R₂ (M:MatchingSlots F 3):Graph V:=fun x y=>x≠y ∧ ((Outer₂ M x ↔ Outer₂ M y) ∨ x=M.left 0 ∨ y=M.left 0)
def B₂ (M:MatchingSlots F 3):Graph V:=fun x y=>x≠y ∧ (((Outer₂ M x ∨ Outer₂ M y) ∧ x≠M.left 0 ∧ y≠M.left 0) ∨ mate M x y)

theorem normalizeOne {q:Nat}(p:Split V q (k-1))(hk:1≤k)(M:MatchingSlots F k)(o:Old F R B)
    (one:Components.oneCross p R)(typ:TypeI R B p):∃N:MatchingSlots F k,R=R₁ N ∧ B=B₁ N:=by
  classical
  obtain ⟨s,r,b⟩:=firstForm p hk M o one typ
  let zero:Fin k:=⟨0,by omega⟩
  let ρ:=transposition zero s.core
  have at0:ρ.f zero=s.core:=by simp [ρ,transposition,swapId]
  let sign(j:Fin k):=decide (j≠zero ∧ M.left (ρ.f j)∈p.u)
  let N:=rearrange M (wildSimple o) ρ sign
  have sL(j:Fin k):N.left j=arrangerL M ρ sign j:=rfl
  have sR(j:Fin k):N.right j=arrangerR M ρ sign j:=rfl
  have dist(j:Fin k)(nz:j≠zero):ρ.f j≠s.core:=fun e=>nz (ρ.inj _ _ (e.trans at0.symm))
  have sides(j:Fin k)(nz:j≠zero):N.left j∈p.x ∧ N.right j∈p.u:=by
    rcases s.oriented _ (dist _ nz) with h|h
    · have miss:=(p.mem _).mp h.1;simpa [sL,sR,arrangerL,arrangerR,sign,nz,miss] using h
    · simpa [sL,sR,arrangerL,arrangerR,sign,nz,h.2] using h
  have outside (x:V):Outer₁ N x ↔ x∉p.u:=by
    constructor
    · rintro ⟨j,nz,rfl⟩;exact (p.mem _).mp (sides j (fun e=>nz (congrArg Fin.val e))).1
    · intro xu;obtain ⟨i,ic,e⟩:=s.covers _ ((p.mem _).mpr xu);obtain ⟨j,rfl⟩:=ρ.onto i
      have jz:j≠zero:=fun h=>ic ((congrArg ρ.f h).trans at0)
      refine ⟨j,fun vv=>jz (Fin.ext vv),?_⟩
      have a:N.right j∈p.u:=(sides j jz).2
      have ee:x=N.left j ∨ x=N.right j:=by
        cases v:sign j <;> simpa [sL,sR,arrangerL,arrangerR,v,endpoint,or_comm] using e
      exact ee.resolve_right (fun h=>xu (h ▸ a))
  have core(x y:V):Pair₀ N x y ↔ Pair (M.left s.core) (M.right s.core) x y:=by
    have c:=arrPair M (wildSimple o) ρ sign zero x y;rw [at0] at c
    constructor
    · rintro ⟨i,h,m⟩;have eq:i=zero:=Fin.ext h;subst i;exact c.mp m
    · intro m;exact ⟨zero,rfl,c.mpr m⟩
  refine ⟨N,?_,?_⟩
  · rw [r];funext x y;apply propext;change (x≠y ∧ ((x∈p.u ∧ y∈p.u) ∨ mate M x y)) ↔ _
    simp only [R₁,outside,Classical.not_not];rw [arrMate]
  · rw [b];funext x y;apply propext;change (x≠y ∧ (x∉p.u ∨ y∉p.u ∨ Pair _ _ x y)) ↔ _
    simp only [B₁,outside,core]

theorem normalizeTwo {q:Nat}(p:Split V q 2)(M:MatchingSlots F 3)(o:Old F R B)
    (one:Components.oneCross p R)(typ:TypeII B p):∃N:MatchingSlots F 3,R=R₂ N ∧ B=B₂ N:=by
  classical
  obtain ⟨t,r,b⟩:=secondForm p M o one typ
  let ρ:=orderThree t.i t.j t.t t.ij t.it t.jt
  have a0:ρ.f 0=t.i:=rfl;have a2:ρ.f 2=t.t:=rfl
  let sign(j:Fin 3):=decide (j=0 ∧ t.z=M.right t.i)
  let N:=rearrange M (wildSimple o) ρ sign
  have root:N.left 0=t.z:=by
    change arrangerL M ρ sign 0=t.z
    rcases t.zHit with l|h
    · have ne:t.z≠M.right t.i:=fun e=>M.dis t.i t.i (l.symm.trans e)
      simp [arrangerL,sign,a0,ne,l.symm]
    · simp [arrangerL,sign,a0,h]
  have out(x:V):Outer₂ N x ↔ x∉p.u:=by
    change (x=arrangerL M ρ sign 2 ∨ x=arrangerR M ρ sign 2) ↔ _
    simp only [arrangerL,arrangerR,sign,show ¬(2:Fin 3)=0 by decide,false_and,decide_false,Bool.false_eq_true,if_false,a2]
    constructor
    · rintro (rfl|rfl);exact (p.mem _).mp t.lOut;exact (p.mem _).mp t.rOut
    · intro h;exact twoCover p.lx t.lOut t.rOut (M.dis _ _) _ ((p.mem _).mpr h)
  refine ⟨N,?_,?_⟩
  · rw [r];funext x y;apply propext;by_cases xx:x∈p.u <;> by_cases yy:y∈p.u <;> simp [redSecond,R₂,out,root,xx,yy]
  · rw [b];funext x y;apply propext;simp only [blueSecond,B₂,out,root];rw [arrMate]
#print axioms normalizeOne
#print axioms normalizeTwo
end A5.Equality
