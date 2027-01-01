import A5TouchInfo
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V]
def DFrame.reverse {R B : Graph V} {m : Nat} (h : DFrame R B m) : DFrame R B m :=
  ⟨h.sr,h.sb,h.cover,h.hm,reverseCycle h.sr h.c,h.no1,h.no2,h.ban,h.X,h.nx,h.lx,h.off⟩
omit [DecidableEq V] in
theorem anchorThree {P : V→Prop} {a b d t : V} (nd : [a,b,d].Nodup) (all : ∀ i,i∈[a,b,d] → P i) (pt : P t) :
    ∃ u v,[t,u,v].Nodup ∧ ∀ i,i∈[t,u,v] → P i := by
  have f := all a (by simp); have g := all b (by simp); have j := all d (by simp)
  by_cases ta : t=a
  · subst t; exact ⟨b,d,nd,all⟩
  by_cases tb : t=b
  · subst t; exact ⟨a,d,by simp at nd ⊢;grind,by intro i mi; simp at mi; grind⟩
  exact ⟨a,b,by simp at nd ⊢;grind,by intro i mi; simp at mi; grind⟩

/-- Looking in the reverse orientation rules out a triple at the
second exterior vertex of a touching pair. -/
theorem secondAtMostTwo {R B : Graph V} {m : Nat} (h : DFrame R B m) {x y a b d : V}
    (mx : x∈h.X) (my : y∈h.X) (xy : x≠y) (nd : [a,b,d].Nodup) (mem : [a,b,d]⊆h.c.s)
    (red : ∀ i,i∈[a,b,d] → R x i) (hit : R y (h.c.next a)) :
    ∀ s t u, [s,t,u].Nodup → [s,t,u]⊆h.c.s → (∀ i,i∈[s,t,u] → R y i) → False := by
  intro s t u n ms ys
  have am := mem (show a∈[a,b,d] by simp)
  let p := h.c.next a
  have ric : p∈h.c.s := h.c.inside a am
  obtain ⟨r,w,nw,ww⟩ := anchorThree (t:=p) (P:=fun i => i∈h.c.s ∧ R y i) n (fun i mi => ⟨ms mi,ys i mi⟩) ⟨ric,hit⟩
  have old : [p,r,w]⊆h.reverse.c.s := fun i mi => (ww i mi).1
  have re : ∀ i,i∈[p,r,w] → R y i := fun i mi => (ww i mi).2
  have hx : R x (h.reverse.c.next p) := by change R x (h.c.prev (h.c.next a)); rw [h.c.inv a am];exact red a (by simp)
  obtain ⟨front⟩ := adjacentInfo h mx my xy nd mem red hit
  obtain ⟨back⟩ := adjacentInfo h.reverse (x:=y) (y:=x) my mx (Ne.symm xy) nw old re hx
  obtain ⟨z,mz,ne⟩ := fresh (bans:=[x,y]) h.nx (by have := h.hm; simp [h.lx];omega)
  have sep : z≠x ∧ z≠y := by simpa using ne
  exact (front.majority z mz sep.2).2 (back.majority z mz sep.1).1

/-- A maximum independent set on a cycle of order 2m+1 with m≥3 has
some two points exactly two steps apart. -/
theorem twoApartMax {R : Graph V} {m : Nat} (c : Cycle R (2*m+1)) (hm : 3≤m) {T : List V}
    (nt : T.Nodup) (st : T⊆c.s) (lt : T.length=m) (ind : ∀ i,i∈T → c.next i∉T) :
    ∃ a,a∈T ∧ c.next (c.next a)∈T := by
  let W := c.s.filter (fun t => decide (t∉T))
  have nw : W.Nodup := c.nd.sublist List.filter_sublist
  obtain ⟨a,b,_ma,_mb,_,A,B,lw⟩ := oddIndependentShifts c T nt st lt ind
  change W.length=m+1 at lw
  obtain ⟨z,mz,ne⟩ := fresh (bans:=[a,b]) nw (by simp; omega)
  have neq : z≠a ∧ z≠b := by simpa using ne
  obtain ⟨r,mr,eq⟩ := List.mem_map.mp ((A z mz).mpr neq.1)
  obtain ⟨s,ms,eq'⟩ := List.mem_map.mp ((B z mz).mpr neq.2)
  have e : c.next (c.next r)=s := by rw [eq,←eq',(cyclePrev c s (st ms)).2]
  exact ⟨r,mr,e.symm ▸ ms⟩

theorem denseSpans {G : Graph V} {U : List V} (nU : U.Nodup) (dense : Dense G U) {a b : V} (ma : a∈U) (mb : b∈U) (ab : a≠b) : Spans G U a b := by
  obtain ⟨es,big,miss⟩ := dense
  obtain ⟨l,n,ll,s⟩ := interiors nU ma mb ab
  obtain ⟨w,h,nw,lw,sw⟩ := densePath es n (by omega) (fun i j mi mj ne _ => miss _ _ (s mi) (s mj) ne)
  have sub : (a::b::w)⊆U := by
    intro i mi; apply s; simp only [List.mem_cons] at mi ⊢; exact mi.imp_right (fun e => e.imp_right (fun m => sw m))
  exact ⟨w,h,nw,fun i => ⟨fun m => sub m,fullBySize nw nU sub (by simp;omega) i⟩⟩
#print axioms secondAtMostTwo
end A5
