import A5CanonicalSplit
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem transportHere {q m:Nat}{a b:Split V q m}{R B:Graph V}(h:largeHere a R B)
    (core:∀x,x∈b.u ↔ x∈a.u)(side:∀x,x∈b.x ↔ x∈a.x):largeHere b R B:=by
  obtain ⟨one,typ⟩:=h
  refine ⟨fun x mx i j mi mj hi hj=>one x ((side x).mp mx) i j ((core i).mp mi) ((core j).mp mj) hi hj,?_⟩
  rcases typ with ⟨⟨s,t,only⟩,conn⟩|⟨z,mz,absent,⟨v,inc⟩,⟨s,t,single⟩⟩
  · apply Or.inl;refine ⟨⟨s,t,fun i j mi mj h=>only i j ((core i).mp mi) ((core j).mp mj) h⟩,?_⟩
    intro x y i j mx my mi mj hi hj path
    exact conn x y i j ((side x).mp mx) ((side y).mp my) ((core i).mp mi) ((core j).mp mj) hi hj (walkMap (fun v w e=>⟨(side v).mp e.1,(side w).mp e.2.1,e.2.2⟩) path)
  · exact .inr ⟨z,(core _).mpr mz,fun ⟨x,mx,blue⟩=>absent ⟨x,(side _).mp mx,blue⟩,⟨v,fun i mi h=>inc i ((core _).mp mi) h⟩,⟨s,t,fun i j mi mj=>single i j ((core _).mp mi) ((core _).mp mj)⟩⟩
theorem canonicalize (H:Host V){q m:Nat}(sz:H.all.length=q+m)(p:Split V q m):
    ∃X:CutKey H m,∀x,x∈(paperSplit H sz X).x ↔ x∈p.x:=by
  let pred:=fun x=>decide (x∈p.x)
  let X:=H.all.filter pred
  have same (x:V):x∈X ↔ x∈p.x:=by simp [X,pred,H.full]
  have nd:X.Nodup:=H.nd.sublist List.filter_sublist
  have len:X.length=p.x.length:=Nat.le_antisymm (size_le nd (fun x h=>(same x).mp h)) (size_le p.nx (fun x h=>(same x).mpr h))
  have mX:X∈subs H.all m:=by rw [←p.lx,←len];exact subsFilter H.all pred
  exact ⟨⟨X,mX⟩,same⟩
noncomputable def allOne (H:Host V){n k:Nat}(sz:H.all.length=(n-1)+(k-1)):List (Tmpl H.all):=
  (subs H.all (k-1)).attach.flatMap (oneSlice H sz)
theorem allOneIff (H:Host V){n k:Nat}(sz:H.all.length=(n-1)+(k-1))(x:V)(t:Tmpl H.all):
    t∈allOne H (n:=n) (k:=k) sz ↔ Nonempty (Large t.red t.blue n k):=by
  constructor
  · intro h;obtain ⟨X,_,mem⟩:=List.mem_flatMap.mp h
    have g:=(sliceIff H sz X x t).mp mem;exact ⟨⟨paperSplit H sz X,g.1,g.2⟩⟩
  · rintro ⟨L⟩;obtain ⟨X,side⟩:=canonicalize H sz L.p
    have cores(x:V):x∈(paperSplit H sz X).u ↔ x∈L.p.u:=by
      have pa:=(paperSplit H sz X).mem x;have pb:=L.p.mem x;have s:=side x
      rw [pa,pb] at s;by_cases a:x∈(paperSplit H sz X).u <;> by_cases b:x∈L.p.u <;> simp_all
    have g:=transportHere ⟨L.one,L.kind⟩ cores side
    exact List.mem_flatMap.mpr ⟨X,List.mem_attach ..,(sliceIff H sz X x t).mpr g⟩
theorem allOneND (H:Host V){n k:Nat}(sz:H.all.length=(n-1)+(k-1))(room:(k-1)+4≤n-1)(pos:0<k-1)(x:V):
    (allOne H (n:=n) (k:=k) sz).Nodup:=by
  refine List.pairwise_flatMap.mpr ⟨fun X _=>sliceND H sz X pos,?_⟩
  have nd:=subsNodup H.nd (k-1)
  have e:List.Pairwise (fun X Y:CutKey H (k-1)=>X.val≠Y.val) (subs H.all (k-1)).attach:=List.pairwise_map.mp (by simpa using nd:((subs H.all (k-1)).attach.map Subtype.val).Nodup)
  apply e.imp;intro X Y ne t mt o mo eq;subst o
  have h:=(sliceIff H sz X x t).mp mt;have g:=(sliceIff H sz Y x t).mp mo
  let A:Large t.red t.blue n k:=⟨paperSplit H sz X,h.1,h.2⟩
  let B:Large t.red t.blue n k:=⟨paperSplit H sz Y,g.1,g.2⟩
  have uniq:=largePartUnique (oldOfLocal H t) A B room
  have same(y:V):y∈X.val ↔ y∈Y.val:=by
    change y∈A.p.x ↔ y∈B.p.x;rw [A.p.mem,B.p.mem,uniq y]
  have can:=subsCanonical H.nd X.property;have can':=subsCanonical H.nd Y.property
  exact ne (can.symm.trans ((List.filter_congr (fun y _=>decide_eq_decide.mpr (same y))).trans can'))
theorem allOneSum (H:Host V){n k:Nat}(sz:H.all.length=(n-1)+(k-1))(w:Nat):
    ((allOne H (n:=n) (k:=k) sz).map (wt w)).sum=binom H.all.length (k-1)*fixedFormula (n-1) (k-1) w:=by
  unfold allOne;rw [cartFlat];simp only [sliceWeight,cartConst,List.length_attach,subsCount]
#print axioms allOneIff
#print axioms allOneND
#print axioms allOneSum
end A5.Components
