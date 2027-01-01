import A5MatchingFirstWitness
namespace A5.Equality
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V] {F:Graph V}
theorem leftOut₂ (M:MatchingSlots F 3)(i:Fin 3):Outer₂ M (M.left i) ↔ i=2:=by
  constructor
  · rintro (h|h);exact M.linj _ _ h;exact False.elim (M.dis i 2 h)
  · rintro rfl;exact .inl rfl
theorem rightOut₂ (M:MatchingSlots F 3)(i:Fin 3):Outer₂ M (M.right i) ↔ i=2:=by
  constructor
  · rintro (h|h);exact False.elim (M.dis 2 i h.symm);exact M.rinj _ _ h
  · rintro rfl;exact .inr rfl
theorem mateSides₂ (M:MatchingSlots F 3){x y:V}(m:mate M x y):Outer₂ M x ↔ Outer₂ M y:=by
  obtain ⟨i,e⟩:=m;rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [leftOut₂,rightOut₂]
theorem outsideMate₂ (M:MatchingSlots F 3){x y:V}(a:Outer₂ M x)(b:Outer₂ M y)(ne:x≠y):mate M x y:=by
  refine ⟨2,?_⟩;unfold Outer₂ endpoint at a b;unfold Pair;grind
theorem twoOld (M:MatchingSlots F 3)(pure:∀x y,F x y ↔ mate M x y):Old F (R₂ M) (B₂ M):=by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨fun i e=>e.1 rfl,?_⟩;intro i j e;exact ⟨Ne.symm e.1,e.2.elim (fun s=>.inl s.symm) (fun q=>.inr q.symm)⟩
  · refine ⟨fun i e=>e.1 rfl,?_⟩;intro i j e
    exact ⟨Ne.symm e.1,e.2.imp (fun h=>⟨h.1.symm,h.2.2,h.2.1⟩) (mateSymm M)⟩
  · intro i j ne
    by_cases a:i=M.left 0;exact .inl ⟨ne,.inr (.inl a)⟩
    by_cases b:j=M.left 0;exact .inl ⟨ne,.inr (.inr b)⟩
    by_cases q:Outer₂ M i ↔ Outer₂ M j;exact .inl ⟨ne,.inl q⟩
    exact .inr ⟨ne,.inl ⟨by by_cases h:Outer₂ M i;exact .inl h;exact .inr (Classical.byContradiction (fun w=>q (iff_of_false h w))),a,b⟩⟩
  · intro x y;rw [pure];constructor
    · intro m;have ne:=matesDistinct M m;exact ⟨⟨ne,.inl (mateSides₂ M m)⟩,ne,.inr m⟩
    · rintro ⟨r,b⟩;rcases b.2 with h|m
      · have a:Outer₂ M x ↔ Outer₂ M y:=r.2.resolve_right (fun v=>v.elim h.2.1 h.2.2)
        exact outsideMate₂ M (h.1.elim id a.mpr) (h.1.elim a.mp id) r.1
      · exact m
theorem splitTwo (H:Host V)(M:MatchingSlots F 3){n:Nat}(sz:H.all.length=n-1+2):
    ∃p:Split V (n-1) 2,∀x,x∈p.x ↔ Outer₂ M x:=by
  let X:List V:=[M.left 2,M.right 2]
  have nx:X.Nodup:=by simp [X,M.dis]
  obtain ⟨U,nu,len,mem⟩:=outside H nx
  refine ⟨⟨U,X,by have t:X.length=2:=rfl;omega,rfl,nu,nx,fun i=>by have:=mem i;change i∈X ↔ ¬i∈U;grind⟩,?_⟩
  intro x;change x∈[_,_] ↔ _;simp [Outer₂,endpoint]
theorem secondExists (H:Host V)(M:MatchingSlots F 3)(pure:∀x y,F x y ↔ mate M x y)
    {n:Nat}(hn:6≤n)(sz:H.all.length=n-1+2):Safe F (R₂ M) (B₂ M) n 6:=by
  classical
  obtain ⟨p,px⟩:=splitTwo H M sz
  have u(x:V):x∈p.u ↔ ¬Outer₂ M x:=by have h:=p.mem x;have q:=px x;grind
  have zU:M.left 0∈p.u:=(u _).mpr (by simp [leftOut₂])
  have cross {x i:V}(mx:x∈p.x)(mi:i∈p.u)(r:R₂ M x i):i=M.left 0:=by
    have xx:=(px x).mp mx;have n:=(u i).mp mi;have out:¬Outer₂ M (M.left 0):=by simp [leftOut₂]
    exact (r.2.resolve_left (fun h=>n (h.mp xx))).resolve_left (fun e=>out (e ▸ xx))
  have no:¬Access (B₂ M) p.x (M.left 0):=by
    rintro ⟨x,m,b⟩;rcases b.2 with a|z
    · exact a.2.2 rfl
    have h:=(mateSides₂ M z).mp ((px _).mp m);simp [leftOut₂] at h
  have core {i j:V}(mi:i∈p.u)(mj:j∈p.u)(b:B₂ M i j):mate M i j:=
    b.2.resolve_left (fun h=>h.1.elim ((u _).mp mi) ((u _).mp mj))
  apply largeSafe (twoOld M pure) (by decide : 3≤3) hn
  refine ⟨p,fun x mx i j mi mj a b=>(cross mx mi a).trans (cross mx mj b).symm,
    .inr ⟨M.left 0,zU,no,⟨M.right 0,?_⟩,M.left 1,M.right 1,?_⟩⟩
  · intro i mi b;exact mateUnique M (core zU mi b) ⟨0,.inl ⟨rfl,rfl⟩⟩
  · intro i j mi mj iz jz b
    obtain ⟨k,h⟩:=core mi mj b
    rcases finThree k with rfl|rfl|rfl
    · exact False.elim (h.elim (fun t=>iz t.1) (fun t=>jz t.2))
    · exact h
    · exact False.elim (((u _).mp mi) (h.elim (fun e=>.inl e.1) (fun e=>.inr e.1)))
#print axioms secondExists
end A5.Equality
