import A5MatchingSecondBound
namespace A5.Equality
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V] {F R B:Graph V} {k:Nat}

structure SecondFrame {q:Nat}(p:Split V q 2)(M:MatchingSlots F 3) where
  z:V
  zin:z∈p.u
  i:Fin 3
  j:Fin 3
  t:Fin 3
  ij:i≠j
  it:i≠t
  jt:j≠t
  iIn:inner p M i
  jIn:inner p M j
  zHit:endpoint M i z
  lOut:M.left t∈p.x
  rOut:M.right t∈p.x
def redSecond {q:Nat}(p:Split V q 2)(z:V):Graph V:=fun x y=>x≠y ∧ ((x∈p.u ↔ y∈p.u) ∨ x=z ∨ y=z)
def blueSecond {q:Nat}(p:Split V q 2)(M:MatchingSlots F 3)(z:V):Graph V:=
  fun x y=>x≠y ∧ (((x∉p.u ∨ y∉p.u) ∧ x≠z ∧ y≠z) ∨ mate M x y)

theorem secondFrame {q:Nat}(p:Split V q (3-1))(M:MatchingSlots F 3)(o:Old F R B)
    (one:Components.oneCross p R)(typ:TypeII B p):∃t:SecondFrame p M,¬Access B p.x t.z:=by
  classical
  obtain ⟨S,T,ns,_nt,us,ut,len,sz,_⟩:=secondSizes p (by decide) M o one typ
  obtain ⟨z,mz,no,_near,d,e,far⟩:=typ
  obtain ⟨i,j,im,jm,ij⟩:=twoRoots ns (by omega)
  obtain ⟨t,tm,_⟩:=fresh (bans:=[]) _nt (by simp [sz])
  have xout:=(secondSides p M o one mz no t).resolve_left ((ut t).mp tm)
  have is:=(us i).mp im;have js:=(us j).mp jm
  have di:i≠t:=fun h=>((ut t).mp tm) (h ▸ is)
  have dj:j≠t:=fun h=>((ut t).mp tm) (h ▸ js)
  by_cases iz:endpoint M i z
  · exact ⟨⟨z,mz,i,j,t,ij,di,dj,is,js,iz,xout.1,xout.2⟩,no⟩
  by_cases jz:endpoint M j z
  · exact ⟨⟨z,mz,j,i,t,Ne.symm ij,dj,di,js,is,jz,xout.1,xout.2⟩,no⟩
  have hit (h:Fin 3)(ins:inner p M h)(nz:¬endpoint M h z):endpoint M h d:=by
    have x:=far _ _ ins.1 ins.2 (fun s=>nz (.inl s.symm)) (fun s=>nz (.inr s.symm)) ((o.2.2.2 _ _).mp (M.edge h)).2
    exact x.elim (fun a=>.inl a.1.symm) (fun a=>.inr a.2.symm)
  exact False.elim (ij (idxUnique M (hit i is iz) (hit j js jz)))

theorem secondForm {q:Nat}(p:Split V q (3-1))(M:MatchingSlots F 3)(o:Old F R B)
    (one:Components.oneCross p R)(typ:TypeII B p):
    ∃t:SecondFrame p M,R=redSecond p t.z ∧ B=blueSecond p M t.z:=by
  classical
  obtain ⟨t,absent⟩:=secondFrame p M o one typ
  obtain ⟨z,mz,no,⟨w,near⟩,d,e,far⟩:=typ
  have zz:z=t.z:=by
    obtain ⟨x,m,_⟩:=fresh (bans:=[]) p.nx (by simp [p.lx])
    have ne:∀i,i∈p.u → x≠i:=fun i u h=>(p.mem x).mp m (h ▸ u)
    exact one x m z t.z mz t.zin ((o.2.2.1 _ _ (ne _ mz)).resolve_right (fun e=>no ⟨x,m,e⟩))
      ((o.2.2.1 _ _ (ne _ t.zin)).resolve_right (fun e=>absent ⟨x,m,e⟩))
  subst z
  have ei:mate M (M.left t.i) (M.right t.i):=⟨t.i,.inl ⟨rfl,rfl⟩⟩
  have ej:mate M (M.left t.j) (M.right t.j):=⟨t.j,.inl ⟨rfl,rfl⟩⟩
  have et:mate M (M.left t.t) (M.right t.t):=⟨t.t,.inl ⟨rfl,rfl⟩⟩
  have zw:mate M t.z w:=by
    rcases t.zHit with h|h
    · have edge:B t.z (M.right t.i):=h ▸ (mateWild M o ei).2
      have rel:mate M t.z (M.right t.i):=h ▸ ei
      exact (near _ t.iIn.2 edge) ▸ rel
    · have edge:B t.z (M.left t.i):=h ▸ o.2.1.2 _ _ (mateWild M o ei).2
      have rel:mate M t.z (M.left t.i):=h ▸ mateSymm M ei
      exact (near _ t.iIn.1 edge) ▸ rel
  have jl:M.left t.j≠t.z:=fun eq=>t.ij (idxUnique M t.zHit (.inl eq.symm))
  have jr:M.right t.j≠t.z:=fun eq=>t.ij (idxUnique M t.zHit (.inr eq.symm))
  have jj:=far _ _ t.jIn.1 t.jIn.2 jl jr (mateWild M o ej).2
  have internal(x y:V)(xu:x∈p.u)(yu:y∈p.u)(b:B x y):mate M x y:=by
    by_cases a:x=t.z
    · subst x;exact (near y yu b) ▸ zw
    by_cases a':y=t.z
    · subst y;exact (near x xu (o.2.1.2 _ _ b)) ▸ mateSymm M zw
    have xy:=far _ _ xu yu a a' b
    refine ⟨t.j,?_⟩;unfold Pair at jj xy ⊢;grind
  have ext(x y:V)(xx:x∈p.x)(yx:y∈p.x)(ne:x≠y):mate M x y:=by
    have cover:=twoCover p.lx t.lOut t.rOut (M.dis t.t t.t)
    refine ⟨t.t,?_⟩;have a:=cover x xx;have b:=cover y yx;unfold Pair;grind
  have redI (x y:V)(xu:x∈p.u)(yu:y∈p.u)(ne:x≠y):R x y:=by
    rcases o.2.2.1 x y ne with h|h
    · exact h
    · exact (mateWild M o (internal _ _ xu yu h)).1
  have redneq {x y:V}(r:R x y):x≠y:=fun e=>o.1.1 _ (e ▸ r)
  have bluneq {x y:V}(r:B x y):x≠y:=fun e=>o.2.1.1 _ (e ▸ r)
  have zU:=t.zin
  have cross {x i:V}(xv:x∉p.u)(iu:i∈p.u): (R x i ↔ i=t.z) ∧ (B x i ↔ i≠t.z):=secondCross p o one zU absent ((p.mem _).mpr xv) iu
  refine ⟨t,?_,?_⟩
  · funext x y;apply propext;constructor
    · intro r;refine ⟨redneq r,?_⟩
      by_cases xu:x∈p.u <;> by_cases yu:y∈p.u
      · exact .inl (iff_of_true xu yu)
      · exact .inr (.inl ((cross yu xu).1.mp (o.1.2 _ _ r)))
      · exact .inr (.inr ((cross xu yu).1.mp r))
      · exact .inl (iff_of_false xu yu)
    · rintro ⟨ne,h⟩
      by_cases xu:x∈p.u <;> by_cases yu:y∈p.u
      · exact redI _ _ xu yu ne
      · apply o.1.2;apply (cross yu xu).1.mpr;grind
      · apply (cross xu yu).1.mpr;grind
      · exact (mateWild M o (ext _ _ ((p.mem _).mpr xu) ((p.mem _).mpr yu) ne)).1
  · funext x y;apply propext;constructor
    · intro b;refine ⟨bluneq b,?_⟩
      by_cases xu:x∈p.u <;> by_cases yu:y∈p.u
      · exact .inr (internal _ _ xu yu b)
      · exact .inl ⟨.inr yu,(cross yu xu).2.mp (o.2.1.2 _ _ b),fun h=>yu (h ▸ zU)⟩
      · exact .inl ⟨.inl xu,fun h=>xu (h ▸ zU),(cross xu yu).2.mp b⟩
      · exact .inr (ext _ _ ((p.mem _).mpr xu) ((p.mem _).mpr yu) (bluneq b))
    · rintro ⟨ne,h|m⟩
      · by_cases xu:x∈p.u <;> by_cases yu:y∈p.u
        · exact False.elim (h.1.elim (fun no=>no xu) (fun no=>no yu))
        · exact o.2.1.2 _ _ ((cross yu xu).2.mpr h.2.1)
        · exact (cross xu yu).2.mpr h.2.2
        · exact (mateWild M o (ext _ _ ((p.mem _).mpr xu) ((p.mem _).mpr yu) ne)).2
      · exact (mateWild M o m).2
#print axioms secondFrame
#print axioms secondForm
end A5.Equality
