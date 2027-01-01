import A5MarkedArc
namespace A5
variable {V : Type} [DecidableEq V]

theorem relativeOutside {u a : List V} (nu : u.Nodup) (na : a.Nodup) (su : a⊆u) :
    ∃X : List V,X.Nodup ∧ (a++X).Perm u ∧ ∀x,x∈X ↔ x∈u ∧ x∉a := by
  classical
  let p (x:V):=decide (x∈a)
  let w:=u.filter p
  let X:=u.filter (fun x=> !(p x))
  have both : (w++X).Perm u:=List.filter_append_perm _ _
  have aw : a⊆w :=by intro x mx;exact List.mem_filter.mpr ⟨su mx,by simp [p,mx]⟩
  have wa : w⊆a :=by intro x mx;simpa [p] using (List.mem_filter.mp mx).2
  have perm:=permSameLength na aw (Nat.le_antisymm (size_le na aw) (size_le (nu.filter _) wa))
  exact ⟨X,nu.filter _,(perm.append_right X).trans both,by simp [X,p]⟩

theorem outsideCliqueLow {G : Graph V} (sg : Simple G) {L : Nat} (c : Cycle G L) (big : 3≤L)
    (maxi : MaxCycleAt G L) {U X : List V} (nx : X.Nodup) (pos : 0<X.length) (p : (c.s++X).Perm U)
    (off : ∀x,x∈X → x∉c.s) (cl : ∀x,x∈X → ∀y,y∈X → x≠y → G x y) :
    ∃x,x∈X ∧ 2*degOn G x U<U.length := by
  apply Classical.byContradiction;intro no
  have high (v : V) (mv:v∈X) : U.length≤2*degOn G v U := Nat.le_of_not_gt (fun lt=>no ⟨v,mv,lt⟩)
  have len:=p.length_eq;rw [List.length_append,c.len] at len
  have cap (v : V) (mv:v∈X) : degOn G v X+1≤X.length := by
    simpa using degreeAvoidList G v nx (E:=[v]) (by simp) (by simpa using mv)
      (by intro a h;simp at h;subst a;exact sg.1 _)
  have de (v : V) : degOn G v U=degOn G v c.s+degOn G v X := (degPerm G v p).symm.trans (degreeAppend ..)
  have lt : X.length≤L := Nat.le_of_not_gt (fun h=>maxi _ h (cliqueCycleList nx (by omega) cl))
  have ind (v : V) (mv:v∈X) (a:V) (ma:a∈c.s) (z:flagEdge G v a=true) : flagEdge G v (c.next a)=false := by
    have g := noConsecutiveExternal sg c big (maxi _ (by omega)) (off v mv) ma ((flagEdge_iff ..).mp z)
    simpa [flagEdge] using g
  by_cases one : X.length=1
  · obtain ⟨x,mx⟩:=List.exists_mem_of_length_pos pos
    have bound:=independentBound c (flagEdge G x) (ind x mx)
    change degOn G x c.s≤L/2 at bound
    have h:=high x mx;rw [de] at h;have :=cap x mx;omega
  obtain ⟨y,inj,mem⟩:=freshSlots X [] nx 2 (by simp;omega)
  let x:=y 0
  let v:=y 1
  have mx : x∈X := (mem 0).1
  have mv : v∈X := (mem 1).1
  have ne : x≠v := fun e=>(by decide : (0:Fin 2)≠1) (inj _ _ e)
  have degpos : 0<degOn G x c.s :=by have h:=high x mx;rw [de] at h;have :=cap x mx;omega
  obtain ⟨a,ma⟩:=List.exists_mem_of_length_pos (l:=c.s.filter (flagEdge G x)) degpos
  have gap (i:Nat) (lo:1≤i) (hi:i≤X.length) : flagEdge G v (iterateStep c.next a i)=false := by
    have g:=gapAfterClique c sg maxi nx cl off lt big mx mv ne (List.mem_filter.mp ma).1
      ((flagEdge_iff ..).mp (List.mem_filter.mp ma).2) i lo hi
    simpa [flagEdge] using g
  have z:=markedArcBound c (flagEdge G v) (List.mem_filter.mp ma).1 lt (ind v mv) gap
  change 2*degOn G v c.s≤L-X.length+1 at z
  have h:=high v mv;rw [de] at h;have :=cap v mv;omega
#print axioms outsideCliqueLow
end A5
