import A5MatchingIso
namespace A5.Equality
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V] {F:Graph V}{k:Nat}
theorem leftOuter (M:MatchingSlots F k)(i:Fin k):Outer₁ M (M.left i) ↔ i.val≠0:=by
  constructor
  · rintro ⟨j,ne,h⟩;exact (M.linj _ _ h) ▸ ne
  · exact fun ne=>⟨i,ne,rfl⟩
theorem rightInner (M:MatchingSlots F k)(i:Fin k):¬Outer₁ M (M.right i):=fun ⟨j,_,h⟩=>M.dis j i h.symm
theorem matesDistinct (M:MatchingSlots F k){x y:V}(m:mate M x y):x≠y:=by
  obtain ⟨i,h⟩:=m;rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact M.dis i i;exact Ne.symm (M.dis i i)
theorem mateOutside (M:MatchingSlots F k){x y:V}(m:mate M x y)(ox:Outer₁ M x):¬Outer₁ M y:=by
  obtain ⟨i,h⟩:=m;rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact rightInner M i;exact False.elim (rightInner M i ox)
theorem pairedCore (M:MatchingSlots F k){x y:V}(m:mate M x y)(a:¬Outer₁ M x)(b:¬Outer₁ M y):Pair₀ M x y:=by
  obtain ⟨i,e⟩:=m;refine ⟨i,?_,e⟩
  apply Classical.byContradiction;intro n;have w:=(leftOuter M i).mpr n
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact a w;exact b w
theorem oneOld (M:MatchingSlots F k)(pure:∀x y,F x y ↔ mate M x y):Old F (R₁ M) (B₁ M):=by
  refine ⟨⟨fun i e=>e.1 rfl,fun i j e=>⟨Ne.symm e.1,e.2.imp And.symm (mateSymm M)⟩⟩,?_,?_,?_⟩
  · refine ⟨fun i e=>e.1 rfl,?_⟩;intro i j e;refine ⟨Ne.symm e.1,?_⟩
    rcases e.2 with h|h|⟨k,z,pr⟩
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨k,z,pr.elim (fun p=>.inr p.symm) (fun p=>.inl p.symm)⟩)
  · intro i j ne;by_cases oi:Outer₁ M i
    · exact .inr ⟨ne,.inl oi⟩
    by_cases oj:Outer₁ M j
    · exact .inr ⟨ne,.inr (.inl oj)⟩
    exact .inl ⟨ne,.inl ⟨oi,oj⟩⟩
  · intro x y;rw [pure];constructor
    · intro m;have ne:=matesDistinct M m;refine ⟨⟨ne,.inr m⟩,ne,?_⟩
      by_cases xO:Outer₁ M x;exact .inl xO
      by_cases yO:Outer₁ M y;exact .inr (.inl yO)
      exact .inr (.inr (pairedCore M m xO yO))
    · rintro ⟨⟨_,h|m⟩,b⟩
      · obtain ⟨i,_,p⟩:=(b.2.resolve_left h.1).resolve_left h.2;exact ⟨i,p⟩
      · exact m

theorem splitOne (H:Host V)(M:MatchingSlots F k){n:Nat}(hk:1≤k)(sz:H.all.length=n-1+(k-1)):
    ∃p:Split V (n-1) (k-1),∀x,x∈p.x ↔ Outer₁ M x:=by
  let j:Fin k:=⟨0,by omega⟩
  let I:=(List.finRange k).erase j
  let X:=I.map M.left
  have nI:I.Nodup:=(finiteHost k).nd.erase _
  have nx:X.Nodup:=mapDistinct M.linj nI
  have length:X.length=k-1:=by have m:j∈List.finRange k:=(finiteHost k).full j;simp [X,I,List.length_erase_of_mem m]
  have iMem(i:Fin k):i∈I ↔ i.val≠0:=by
    rw [show i∈I ↔ i≠j ∧ i∈(finiteHost k).all from (finiteHost k).nd.mem_erase_iff]
    simp only [(finiteHost k).full,and_true]
    exact ⟨fun n t=>n (Fin.ext t),fun n t=>n (congrArg Fin.val t)⟩
  obtain ⟨U,nu,count,mem⟩:=outside H nx
  refine ⟨⟨U,X,by omega,length,nu,nx,fun x=>by have:=mem x;change x∈X ↔ ¬x∈U;grind⟩,?_⟩
  intro x;change x∈X ↔ _;constructor
  · intro m;obtain ⟨i,mi,e⟩:=List.mem_map.mp m;exact ⟨i,(iMem i).mp mi,e.symm⟩
  · rintro ⟨i,hi,rfl⟩;exact List.mem_map.mpr ⟨i,(iMem i).mpr hi,rfl⟩
theorem firstExists (H:Host V)(M:MatchingSlots F k)(pure:∀x y,F x y ↔ mate M x y)
    {n:Nat}(hk:3≤k)(hn:2*k≤n)(sz:H.all.length=n-1+(k-1)):Safe F (R₁ M) (B₁ M) n (2*k):=by
  classical
  obtain ⟨p,px⟩:=splitOne H M (by omega) sz
  have u(x:V):x∈p.u ↔ ¬Outer₁ M x:=by have h:=p.mem x;have e:=px x;grind
  have red {x i:V}(mx:x∈p.x)(e:R₁ M x i):mate M x i:=e.2.resolve_left (fun h=>h.1 ((px _).mp mx))
  have one:Components.oneCross p (R₁ M):=fun _ mx _ _ _ _ e f=>mateUnique M (red mx e) (red mx f)
  let z:Fin k:=⟨0,by omega⟩
  apply largeSafe (oneOld M pure) hk hn
  refine ⟨p,one,.inl ⟨⟨M.left z,M.right z,?_⟩,?_⟩⟩
  · intro x y mx my e;obtain ⟨i,iz,h⟩:=(e.2.resolve_left ((u _).mp mx)).resolve_left ((u _).mp my)
    have eq:i=z:=Fin.ext iz;exact eq ▸ h
  · intro x y i j mx my _ _ rx ry w
    have inv:Invariant (Induced (R₁ M) p.x) id:=by
      intro a b h;exact False.elim (mateOutside M (red h.1 h.2.2) ((px _).mp h.1) ((px _).mp h.2.1))
    have eq:x=y:=w.same inv;subst y;exact mateUnique M (red mx rx) (red mx ry)
#print axioms firstExists
end A5.Equality
