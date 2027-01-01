import A5FourSlotFormula
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem edgeOnlyPair{G:Graph V}(sg:Simple G){u v x y:V}(hx:x∈[u,v])(hy:y∈[u,v])(e:G x y):Pair u v x y:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact False.elim (sg.1 _ e)
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  · exact False.elim (sg.1 _ e)
theorem twoPathIsA{G:Graph V}(sg:Simple G)(p:PathSlot G 3):CoreAndEdge G 3:=by
  obtain ⟨a,b,c,ac,S,nd,len,ao,bo,_,cf,ab,bc,co,cl⟩:=p
  obtain ⟨u,v,rfl⟩:=pairExtract len
  have ns:[a,b,c].Nodup:=by have n:a≠b:=fun e=>sg.1 _ (e ▸ ab);have n':b≠c:=fun e=>sg.1 _ (e ▸ bc);simp [ac,n,n']
  have act:=connectedNoIsolated sg nd (by simp) co
  obtain ⟨y,uy⟩:=act u (by simp)
  have um:u∈[u,v]:=by simp
  have vm:v∈[u,v]:=by simp
  have off(z:V)(h:z∈[u,v]):z∉[a,b,c]:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e);exact ao (e ▸ h);exact bo (e ▸ h);exact cf (e ▸ h)
  have notu:=off _ um;have uv:G u v:=by
    rcases cl u y uy with (m|m)|(m|m)|m
    · exact False.elim (notu (by simp [m.1]))
    · exact False.elim (notu (by simp [m.1]))
    · exact False.elim (notu (by simp [m.1]))
    · exact False.elim (notu (by simp [m.1]))
    · have q:y=v:=(show y=u ∨ y=v by simpa using m.2).resolve_left (fun h=>sg.1 _ (h ▸ uy));exact q ▸ uy
  refine ⟨u,v,[a,b,c],ns,rfl,off _ um,off _ vm,uv,?_,?_⟩
  · intro x y xy;rcases cl x y xy with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|q
    · exact .inr ⟨by simp,by simp⟩
    · exact .inr ⟨by simp,by simp⟩
    · exact .inr ⟨by simp,by simp⟩
    · exact .inr ⟨by simp,by simp⟩
    · exact .inl (edgeOnlyPair sg q.1 q.2 xy)
  · intro f inv x y mx my
    have eq(z:V)(zv:z∈[a,b,c]):f z=f b:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at zv
      rcases zv with rfl|rfl|rfl;exact inv _ _ ab;rfl;exact (inv _ _ bc).symm
    exact (eq x mx).trans (eq y my).symm
theorem doubleThreeIff(H:Host V){G:Graph V}(sg:Simple G):
    DoubleEdgeSlot G 3 ↔ MatchingEdges G ∧ (supportKey H.all G).length=6:=by
  have sizes:=BShapeSizes H sg 3 (by decide)
  constructor
  · intro x;have b:TestB G 3:=(testBShapes sg 3).mpr (.inr x);have rk:=(testBBridged H sg (by decide) b).1;have sz:=sizes.2 x
    refine ⟨(actualSupportRank H.nd sg (fun a b e=>⟨H.full a,H.full b⟩)).2 ?_,sz⟩;omega
  · rintro ⟨mt,size⟩;rcases (testBShapes sg 3).mp (threeMatchingB H sg mt size) with p|q
    · have n:=sizes.1 p;omega
    · exact q
theorem doubleThreeCount(H:Host V):countS (allGraphs H.all H.nd) (fun G=>DoubleEdgeSlot G 3)=binom H.all.length 6*15:=by
  classical
  apply countSupportFactor
  · intro G s p;exact ((doubleThreeIff H s).mp p).2
  · intro X key;obtain ⟨sub,len⟩:=subsSound key;have nd:=sub.nodup H.nd
    have look(G:Graph V):G∈activeWhere (fun G=>DoubleEdgeSlot G 3) X ↔ G∈perfects X nd:=by
      rw [activeWhereIff _ X nd,perfectsIff];constructor
      · rintro ⟨sg,su,ac,p⟩;exact ⟨sg,su,((doubleThreeIff H sg).mp p).1,ac⟩
      · rintro ⟨sg,su,mt,ac⟩;exact ⟨sg,su,ac,(doubleThreeIff H sg).mpr ⟨mt,(exactSupportSize H nd (supportGraphIff su ac)).trans len⟩⟩
    have c:=Nat.le_antisymm (size_le ((activeND X).filter _) (fun G v=>(look G).mp v)) (size_le (perfectsND nd) (fun G v=>(look G).mpr v))
    exact c.trans (perfectCount 3 X nd len)
theorem mTwoS0(H:Host V):countS (allGraphs H.all H.nd) (fun G=>InSlot H G 3)=numberA H.all.length 3+binom H.all.length 6*15:=by
  let A:=allGraphs H.all H.nd
  have eq:=countEq A (fun G=>InSlot H G 3) (fun G=>TestA G 3 ∨ DoubleEdgeSlot G 3) (fun G g=>by
    have sg:=((allGraphsIff H.nd G).mp g).1;dsimp only;rw [slotExactly H sg (by decide),testBShapes sg 3]
    constructor
    · rintro (a|p|d);exact .inl a;exact .inl ((testAShapes sg 3).mpr (.inr (twoPathIsA sg p)));exact .inr d
    · rintro (a|d);exact .inl a;exact .inr (.inr d))
  have dis:=countSplit A (fun G=>TestA G 3) (fun G=>DoubleEdgeSlot G 3) (fun G g p d=>by
    have sg:=((allGraphsIff H.nd G).mp g).1;have s:=((doubleThreeIff H sg).mp d).2;have t:=AShapeSizes H sg 3 (by decide)
    rcases (testAShapes sg 3).mp p with z|z;have n:=t.1 z;omega;have n:=t.2 z;omega)
  apply eq.trans;apply dis.trans;dsimp only [A];rw [testACount H 3 (by decide),doubleThreeCount]
#print axioms mTwoS0
end A5.Components
