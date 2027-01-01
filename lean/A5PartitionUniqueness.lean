import A5FiniteSlots
namespace A5
set_option grind.warning false
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem twoInteriorEdges {R B:Graph V} {n k:Nat} (sb:Simple B) (l:Large R B n k):
    ∃a b c d,∀i j,i∈l.p.u → j∈l.p.u → B i j → Pair a b i j ∨ Pair c d i j:=by
  rcases l.kind with ⟨⟨a,b,h⟩,_⟩|⟨z,_mz,_no,⟨t,hit⟩,⟨a,b,h⟩⟩
  · exact ⟨a,b,a,b,fun i j mi mj e=>.inl (h i j mi mj e)⟩
  · refine ⟨z,t,a,b,?_⟩;intro i j mi mj e
    by_cases zi:i=z
    · subst i;exact .inl (.inl ⟨rfl,hit _ mj e⟩)
    by_cases zj:j=z
    · subst j;exact .inl (.inr ⟨hit _ mi (sb.2 _ _ e),rfl⟩)
    exact .inr (h _ _ mi mj zi zj e)
theorem fourIntersection {q m:Nat} (a b:Split V q m) (room:m+4≤q):
    ∃f:Fin 4→V,(∀i j,f i=f j → i=j) ∧ ∀i,f i∈a.u ∧ f i∈b.u:=by
  let p (v:V):=decide (v∈b.u)
  let z:=a.u.filter p
  have nz:z.Nodup:=a.nu.sublist List.filter_sublist
  have other:=size_le (a.nu.sublist (List.filter_sublist (p:=fun i=>!(p i)))) (w:=b.x) (by
    intro v mv;apply (b.mem v).mpr;intro h
    have e:p v=true:=by simp [p,h]
    have no:(!(p v))=true:=(List.mem_filter.mp mv).2;simp [e] at no)
  have leng:=cutLength a.u p
  have cap:4≤z.length:=by dsimp [z];rw [a.lu] at leng;rw [b.lx] at other;omega
  refine ⟨entry z cap,entryInj nz cap,?_⟩
  intro i
  have mem:entry z cap i∈z:=List.getElem_mem ..
  exact ⟨(List.mem_filter.mp mem).1,of_decide_eq_true (List.mem_filter.mp mem).2⟩
theorem fixedSecond {a b x y:V} (h:Pair a b x y) : y=(if x=a then b else a):=by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> split <;> grind
theorem largePartSubset {F R B:Graph V} {n k:Nat} (o:Old F R B) (a b:Large R B n k)
    (room:(k-1)+4≤n-1) : a.p.u⊆b.p.u:=by
  classical
  obtain ⟨f,inj,both⟩:=fourIntersection a.p b.p room
  obtain ⟨x,y,z,w,two⟩:=twoInteriorEdges o.2.1 a
  intro v ma;apply Classical.byContradiction;intro notb
  have out: v∈b.p.x:=(b.p.mem v).mpr notb
  let t:=if h:∃i,R v (f i) then Classical.choose h else (0:Fin 4)
  have hat (i:Fin 4) (e:R v (f i)):f i=f t:=by
    have h:∃i,R v (f i):=⟨i,e⟩
    have rt:R v (f t):=by simpa [t,h] using Classical.choose_spec h
    exact b.one v out _ _ (both i).2 (both t).2 e rt
  let targets:=[f t,if v=x then y else x,if v=z then w else z]
  have sub: (List.finRange 4).map f⊆targets:=by
    rintro u mem
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
    have ne:v≠f i:=fun e=>notb (e ▸ (both i).2)
    rcases o.2.2.1 v (f i) ne with red|blue
    · simp [targets,hat i red]
    · rcases two v (f i) ma (both i).1 blue with h|h <;> simp [targets,fixedSecond h]
  have impossible:=size_le (mapDistinct inj (by decide : (List.finRange 4).Nodup)) sub
  simp [targets] at impossible
theorem largePartUnique {F R B:Graph V} {n k:Nat} (o:Old F R B) (a b:Large R B n k)
    (room:(k-1)+4≤n-1) : ∀v,v∈a.p.u ↔ v∈b.p.u:=by
  intro v;exact ⟨fun h=>largePartSubset o a b room h, fun h=>largePartSubset o b a room h⟩
#print axioms largePartUnique
end A5

