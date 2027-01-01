import A5MatchingFirstForm
namespace A5.Equality
set_option grind.warning false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V] {F R B:Graph V} {k:Nat}
def tips (M:MatchingSlots F k)(S:List (Fin k)):=S.map M.left++S.map M.right
theorem ndTips (M:MatchingSlots F k){S:List (Fin k)}(nd:S.Nodup):(tips M S).Nodup:=by
  refine List.pairwise_append.mpr ⟨mapDistinct M.linj nd,mapDistinct M.rinj nd,?_⟩
  intro a ma b mb;obtain ⟨i,_,rfl⟩:=List.mem_map.mp ma;obtain ⟨j,_,rfl⟩:=List.mem_map.mp mb;exact M.dis i j
theorem lenTips (M:MatchingSlots F k)(S:List (Fin k)):(tips M S).length=2*S.length:=by simp [tips];omega
theorem tipsMem (M:MatchingSlots F k)(S:List (Fin k))(x:V):x∈tips M S ↔ ∃i,i∈S ∧ endpoint M i x:=by
  simp only [tips,List.mem_append,List.mem_map,endpoint];constructor
  · rintro (⟨i,m,h⟩|⟨i,m,h⟩)
    · exact ⟨i,m,.inl h.symm⟩
    · exact ⟨i,m,.inr h.symm⟩
  · rintro ⟨i,m,h|h⟩
    · exact .inl ⟨i,m,h.symm⟩
    · exact .inr ⟨i,m,h.symm⟩
theorem noTriple (M:MatchingSlots F 3)(o:Old F R B)(t:Triple R B):False:=by
  have pure (x i:V)(mx:x∈t.p.x)(mi:i∈t.p.u)(r:R x i):¬B x i:=by
    obtain ⟨j,mj,miss⟩:=t.missing x mx
    have e:=(o.2.2.1 x j (fun h=>(t.p.mem x).mp mx (h ▸ mj))).resolve_right miss
    exact (t.one x mx i j mi mj r e).symm ▸ miss
  have u (x y:V)(edge:F x y): x∈t.p.x++[t.a,t.b,t.c]:=by
    obtain ⟨r,b⟩:=(o.2.2.2 _ _).mp edge
    by_cases xu:x∈t.p.u
    · by_cases yu:y∈t.p.u
      · exact List.mem_append_right _ (t.inside _ _ xu yu b).1
      exact False.elim (pure y x ((t.p.mem _).mpr yu) xu (o.1.2 _ _ r) (o.2.1.2 _ _ b))
    exact List.mem_append_left _ ((t.p.mem _).mpr xu)
  let S:=List.finRange 3
  have sub:tips M S⊆t.p.x++[t.a,t.b,t.c]:=by
    intro x m;obtain ⟨i,_,h|h⟩:=(tipsMem M S x).mp m
    · exact h ▸ u _ _ (M.edge i)
    · exact h ▸ u _ _ ((o.2.2.2 _ _).mpr ⟨o.1.2 _ _ (mateWild M o ⟨i,.inl ⟨rfl,rfl⟩⟩).1,o.2.1.2 _ _ (mateWild M o ⟨i,.inl ⟨rfl,rfl⟩⟩).2⟩)
  have z:=size_le (ndTips M (finiteHost 3).nd) sub;simp [lenTips,finiteHost,t.p.lx] at z

theorem secondCross {q m:Nat}(p:Split V q m)(o:Old F R B)(one:Components.oneCross p R){z:V}
    (mz:z∈p.u)(no:¬Access B p.x z){x i:V}(mx:x∈p.x)(mi:i∈p.u):
    (R x i ↔ i=z) ∧ (B x i ↔ i≠z):=by
  have ne (t:V)(mt:t∈p.u):x≠t:=fun h=>(p.mem x).mp mx (h ▸ mt)
  have noB:¬B x z:=fun e=>no ⟨x,mx,e⟩
  have rz: R x z:=(o.2.2.1 x z (ne _ mz)).resolve_right noB
  have ri:R x i ↔ i=z:=⟨fun e=>one x mx i z mi mz e rz,fun h=>h ▸ rz⟩
  exact ⟨ri,fun e h=>noB (h ▸ e),fun h=>(o.2.2.1 x i (ne _ mi)).resolve_left (fun e=>h (ri.mp e))⟩
theorem secondSides {q m:Nat}(p:Split V q m)(M:MatchingSlots F k)(o:Old F R B)
    (one:Components.oneCross p R){z:V}(mz:z∈p.u)(no:¬Access B p.x z)(i:Fin k):
    inner p M i ∨ (M.left i∈p.x ∧ M.right i∈p.x):=by
  have e:=mateWild M o (x:=M.left i) (y:=M.right i) ⟨i,.inl ⟨rfl,rfl⟩⟩
  have ex {x a:V}(mx:x∈p.x)(ma:a∈p.u)(r:R x a)(b:B x a):False:=by
    have h:=secondCross p o one mz no mx ma;exact (h.2.mp b) (h.1.mp r)
  by_cases l:M.left i∈p.u <;> by_cases r:M.right i∈p.u
  · exact .inl ⟨l,r⟩
  · exact False.elim (ex ((p.mem _).mpr r) l (o.1.2 _ _ e.1) (o.2.1.2 _ _ e.2))
  · exact False.elim (ex ((p.mem _).mpr l) r e.1 e.2)
  · exact .inr ⟨(p.mem _).mpr l,(p.mem _).mpr r⟩

theorem secondSizes {q:Nat}(p:Split V q (k-1))(hk:3≤k)(M:MatchingSlots F k)(o:Old F R B)
    (one:Components.oneCross p R)(typ:TypeII B p):
    ∃S T:List (Fin k),S.Nodup ∧ T.Nodup ∧ (∀i,i∈S ↔ inner p M i) ∧ (∀i,i∈T ↔ ¬inner p M i) ∧
      S.length=2 ∧ T.length=1 ∧ k=3:=by
  classical
  obtain ⟨z,mz,no,near,d,e,far⟩:=typ
  let U:=List.finRange k;let S:=U.filter (fun i=>decide (inner p M i));let T:=U.filter (fun i=> !(decide (inner p M i)))
  have us(i:Fin k):i∈S ↔ inner p M i:=by simp [S,U,List.finRange,List.mem_ofFn]
  have ut(i:Fin k):i∈T ↔ ¬inner p M i:=by simp [T,U,List.finRange,List.mem_ofFn]
  have ns:S.Nodup:=(finiteHost k).nd.filter _;have nt:T.Nodup:=(finiteHost k).nd.filter _
  have sub:tips M T⊆p.x:=by
    intro x mx;obtain ⟨i,mi,h|h⟩:=(tipsMem M T x).mp mx <;>
      obtain e:=(secondSides p M o one mz no i).resolve_left ((ut i).mp mi)
    · exact h ▸ e.1
    · exact h ▸ e.2
  have ext:=size_le (ndTips M nt) sub;rw [lenTips,p.lx] at ext
  let choose (i:Fin k):=if endpoint M i z then z else d
  have pickEnd (i:Fin k)(m:i∈S):endpoint M i (choose i):=by
    by_cases ez:endpoint M i z
    · simpa [choose,ez] using ez
    have edge:=far _ _ ((us i).mp m).1 ((us i).mp m).2 (fun h=>ez (.inl h.symm)) (fun h=>ez (.inr h.symm)) ((o.2.2.2 _ _).mp (M.edge i)).2
    simp only [choose,if_neg ez];exact edge.elim (fun h=>.inl h.1.symm) (fun h=>.inr h.2.symm)
  have nd:(S.map choose).Nodup:=List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun ha hb ne eq=>ne (idxUnique M (pickEnd _ ha) (eq ▸ pickEnd _ hb))) ns)
  have ss:S.map choose⊆[z,d]:=by
    intro x mx;obtain ⟨i,_,rfl⟩:=List.mem_map.mp mx;by_cases ez:endpoint M i z <;> simp [choose,ez]
  have cap:=size_le nd ss;simp at cap
  have len:=cutLength U (fun i=>decide (inner p M i));change S.length+T.length=U.length at len
  have ulen:U.length=k:=List.length_finRange
  exact ⟨S,T,ns,nt,us,ut,by omega,by omega,by omega⟩
#print axioms noTriple
#print axioms secondCross
#print axioms secondSizes
end A5.Equality
