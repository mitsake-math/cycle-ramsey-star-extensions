import A5GapLacing
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1200000
variable {V : Type} [DecidableEq V]
omit [DecidableEq V] in
private theorem perm3 (a b c : V) : [a,c,b].Perm [a,b,c] ∧ [b,a,c].Perm [a,b,c] ∧
      [b,c,a].Perm [a,b,c] ∧ [c,a,b].Perm [a,b,c] ∧ [c,b,a].Perm [a,b,c] := by
  have x : [a,c,b].Perm [a,b,c] := .cons a (.swap b c [])
  have y : [b,a,c].Perm [a,b,c] := .swap a b [c]
  have z : [b,c,a].Perm [b,a,c] := .cons b (.swap a c [])
  have t : [c,a,b].Perm [a,c,b] := .swap a c [b]
  exact ⟨x,y,z.trans y,t.trans x,(List.Perm.swap b c [a]).trans (z.trans y)⟩

omit [DecidableEq V] in
theorem triangleEnds {G : Graph V} {x y a b c : V}
    (x1 : G x a ∨ G x b) (x2 : G x a ∨ G x c) (y1 : G y a ∨ G y c) (y2 : G y b ∨ G y c) :
    ∃ i j h, [i,j,h].Perm [a,b,c] ∧ G x i ∧ G y h := by
  have pm := perm3 a b c
  by_cases yc : G y c
  · rcases x1 with xa|xb
    · exact ⟨a,b,c,.refl _,xa,yc⟩
    exact ⟨b,a,c,pm.2.1,xb,yc⟩
  have ya := y1.resolve_right yc; have yb := y2.resolve_right yc
  rcases x2 with xa|xc
  · exact ⟨a,c,b,pm.1,xa,yb⟩
  exact ⟨c,b,a,pm.2.2.2.2,xc,ya⟩

omit [DecidableEq V] in
theorem orderedMember {g : V→V→List V} {X : List V} {x y : V} {zs : List V}
    (sub : (x::y::zs)⊆X) (nd : (x::y::zs).Nodup) :
    ∀ a,a∈orderedGaps g x y zs → ∃ i j, i∈X ∧ j∈X ∧ i≠j ∧ g i j=a := by
  induction zs generalizing x with
  | nil =>
    intro a ma; have h : a=g x y := by simpa [orderedGaps] using ma
    exact ⟨x,y,sub (by simp),sub (by simp),fun e => (List.nodup_cons.mp nd).1 (by simp [e]),h.symm⟩
  | cons z zs ih =>
    intro a ma
    rcases List.mem_cons.mp ma with rfl|ma
    · exact ⟨x,z,sub (by simp),sub (by simp),fun e => (List.nodup_cons.mp nd).1 (by simp [e]),rfl⟩
    exact ih (x:=z) (by intro a ma; apply sub; simp only [List.mem_cons] at *; grind)
      (by simp only [List.nodup_cons,List.mem_cons,not_or] at nd ⊢; grind) a ma

/-- Implements the exceptional Hall equality of the equal-target
large-neighbourhood proof: the two distinguished gap lists coincide as
sets, and all other lists are contained in that same list. -/
theorem hallCycleEquality {G : Graph V} (sg : Simple G) {g : V→V→List V} {ins ext : List V}
    (edges : ∀ x y, x∈ext → y∈ext → ∀ z, z∈g x y → z∈ins ∧ G x z ∧ G z y)
    (dis : ∀ x, x∈ext → x∉ins) {x y a b c : V} {zs : List V}
    (sub : (x::y::zs)⊆ext) (nz : (x::y::zs).Nodup)
    (nd3 : [a,b,c].Nodup) (fresh3 : ∀ t,t∈[a,b,c] → t∉ins ∧ t∉ext)
    (tri : IsCliqueOn G [a,b,c])
    (access : ∀ t,t∈ext → ∀ i j, i∈[a,b,c] → j∈[a,b,c] → i≠j → G t i ∨ G t j)
    (ban : ¬Nonempty (Cycle G (2*(zs.length+2)+2)))
    {A B : List V} {rest : List (List V)} (reorder : (orderedGaps g y x zs).Perm (A::B::rest))
    (low : ∀ i j, i∈ext → j∈ext → i≠j → (g i j).Nodup ∧ rest.length≤(g i j).length)
    (goodA : rest.length+1≤A.length) (goodB : rest.length+1≤B.length) :
    A.length=rest.length+1 ∧ (∀ v,v∈A ↔ v∈B) ∧ ∀ l,l∈orderedGaps g y x zs → l⊆A := by
  have sub' : (y::x::zs)⊆ext := by intro i mi; apply sub; simp only [List.mem_cons] at *; grind
  have nz' : (y::x::zs).Nodup := by simp only [List.nodup_cons,List.mem_cons,not_or] at nz ⊢; grind
  have lc (l : List V) (ml : l∈A::B::rest) : l.Nodup ∧ rest.length≤l.length := by
    obtain ⟨i,j,mi,mj,ne,eq⟩ := orderedMember sub' nz' l (reorder.mem_iff.mpr ml)
    rw [←eq]; exact low i j mi mj ne
  have na := (lc A (by simp)).1; have nb := (lc B (by simp)).1
  rcases tightHall A B rest na nb goodA goodB (fun t mt => lc t (by simp [mt])) with ⟨picks,fit,np⟩|⟨U,nU,lU,all⟩
  · obtain ⟨ps,e,f⟩ := permFit reorder.symm fit
    have mx := sub (show x∈x::y::zs by simp); have my := sub (show y∈x::y::zs by simp)
    obtain ⟨i,j,k,pr,xi,yk⟩ := triangleEnds (x:=x) (y:=y) (a:=a) (b:=b) (c:=c)
      (access x mx a b (by simp) (by simp) (by simp at nd3; grind))
      (access x mx a c (by simp) (by simp) (by simp at nd3; grind))
      (access y my a c (by simp) (by simp) (by simp at nd3; grind))
      (access y my b c (by simp) (by simp) (by simp at nd3; grind))
    have nd := pr.nodup_iff.mpr nd3
    have mi := pr.mem_iff.mp (show i∈[i,j,k] by simp)
    have mj := pr.mem_iff.mp (show j∈[i,j,k] by simp)
    have mk := pr.mem_iff.mp (show k∈[i,j,k] by simp)
    exact False.elim (ban (closeTriangleFit sg g ins ext edges dis sub nz f (e.nodup_iff.mp np)
      nd (fun t mt => fresh3 t (pr.mem_iff.mp mt)) xi (tri i j mi mj (by simp at nd; grind))
      (tri j k mj mk (by simp at nd; grind)) yk))
  have aU := all A (by simp); have bU := all B (by simp)
  have sa := size_le na aU; have sb := size_le nb bU
  have lA : A.length=U.length := by omega
  have lB : B.length=U.length := by omega
  have Ua := fullBySize na nU aU lA; have Ub := fullBySize nb nU bU lB
  exact ⟨by omega,fun v => ⟨fun h => Ub v (aU h),fun h => Ua v (bU h)⟩,
    fun l ml i mi => Ua i (all l (reorder.mem_iff.mp ml) mi)⟩
#print axioms hallCycleEquality
end A5
