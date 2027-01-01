import A5RankBridgeCount
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem supportLive(G:Graph V)(u:List V)(x:V):(x∈supportKey u G) ↔ x∈u ∧ Active G x:=by classical simp [supportKey]
def MatchingEdges(G:Graph V):Prop:=∀x y z,G x y→G x z→y=z
theorem activeJoin{u X:List V}(nd:u.Nodup)(nx:X.Nodup)(inc:X⊆u)(L:Tmpl X)(R:Tmpl (rest u X)):
    (supportKey u (join inc L R).red).length=(supportKey X L.red).length+(supportKey (rest u X) R.red).length:=by
  classical
  let Y:=rest u X;let A:=supportKey u (join inc L R).red;let B:=supportKey X L.red;let C:=supportKey Y R.red
  have eq(x:V):x∈A ↔ x∈B++C:=by
    rw [List.mem_append];change x∈supportKey u (join inc L R).red ↔ x∈supportKey X L.red ∨ x∈supportKey Y R.red
    rw [supportLive,supportLive,supportLive];constructor
    · rintro ⟨_,y,hit⟩;rcases hit with l|r
      · exact .inl ⟨(L.lr _ _ l).1,y,l⟩
      · exact .inr ⟨(R.lr _ _ r).1,y,r⟩
    · rintro (⟨mx,y,l⟩|⟨mx,y,r⟩);exact ⟨inc mx,y,.inl l⟩;exact ⟨(restIff.mp mx).1,y,.inr r⟩
  have na:A.Nodup:=nd.filter _
  have nb:B.Nodup:=nx.filter _;have ny:Y.Nodup:=nd.filter _;have nc:C.Nodup:=ny.filter _
  have nbc:(B++C).Nodup:=List.pairwise_append.mpr ⟨nb,nc,fun x mx y my e=>(restIff.mp ((supportLive ..).mp my).1).2 (e ▸ ((supportLive ..).mp mx).1)⟩
  have h:A.length=(B++C).length:=Nat.le_antisymm (size_le na (fun x m=>(eq x).mp m)) (size_le nbc (fun x m=>(eq x).mpr m))
  simpa only [List.length_append] using h
theorem matchingJoin{u X:List V}(inc:X⊆u)(L:Tmpl X)(R:Tmpl (rest u X))(l:MatchingEdges L.red)(r:MatchingEdges R.red):MatchingEdges (join inc L R).red:=by
  rintro x y z (a|a) (b|b)
  · exact l x y z a b
  · exact False.elim ((restIff.mp (R.lr _ _ b).1).2 (L.lr _ _ a).1)
  · exact False.elim ((restIff.mp (R.lr _ _ a).1).2 (L.lr _ _ b).1)
  · exact r x y z a b
theorem twoSupportMatching{u:List V}(G:Graph V)(s:Simple G)(sp:Supported G u)(cap:u.length≤2):MatchingEdges G:=by
  intro x y z a b;apply Classical.byContradiction;intro ne
  have xy:x≠y:=fun e=>s.1 _ (e ▸ a);have xz:x≠z:=fun e=>s.1 _ (e ▸ b)
  have nd:[x,y,z].Nodup:=by simp [xy,xz,ne]
  have t:=size_le nd (w:=u) (fun i m=>by rcases List.mem_cons.mp m with rfl|m;exact (sp _ _ a).1;rcases List.mem_cons.mp m with rfl|m;exact (sp _ _ a).2;have z':i=z:=List.mem_singleton.mp m;subst i;exact (sp _ _ b).2)
  simp at t;omega
theorem rootCap{X:List V}(T:Tmpl X):
    (supportKey X T.red).length≤2*(X.length-1) ∧ ((supportKey X T.red).length=2*(X.length-1) → MatchingEdges T.red):=by
  classical
  have len:(supportKey X T.red).length≤X.length:=List.length_filter_le ..
  by_cases small:X.length≤1
  · have ed:∀i j,¬T.red i j:=by
      intro x y e;have ne:x≠y:=fun h=>T.sr.1 _ (h ▸ e)
      have nd:[x,y].Nodup:=by simp [ne]
      have cap:=size_le nd (w:=X) (fun i m=>by rcases List.mem_cons.mp m with rfl|h;exact (T.lr _ _ e).1;have z:i=y:=List.mem_singleton.mp h;subst i;exact (T.lr _ _ e).2)
      simp at cap;omega
    have empty:supportKey X T.red=[]:=by apply List.eq_nil_iff_forall_not_mem.mpr;intro x m;obtain ⟨y,e⟩:=((supportLive ..).mp m).2;exact ed _ _ e
    rw [empty];exact ⟨Nat.zero_le _,fun _=>twoSupportMatching T.red T.sr T.lr (by omega)⟩
  · exact ⟨by omega,fun h=>twoSupportMatching T.red T.sr T.lr (by omega)⟩
theorem supportRankCore(n:Nat):∀u:List V,u.length=n→∀(_nd:u.Nodup)(t:Tmpl u),
    (supportKey u t.red).length≤2*graphRank t.red u ∧ ((supportKey u t.red).length=2*graphRank t.red u → MatchingEdges t.red):=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro u le nd t;cases u with
    | nil=>exact ⟨Nat.zero_le _,fun _=>twoSupportMatching _ t.sr t.lr (by simp)⟩
    | cons a l=>
      cases le;have m: t∈(keysOf a l).attach.flatMap (cell nd):=(decomposition nd).mem_iff.mpr (allMem nd t)
      obtain ⟨X,_,h⟩:=List.mem_flatMap.mp m;obtain ⟨L,ml,ss⟩:=List.mem_flatMap.mp h;obtain ⟨R,_,rfl⟩:=List.mem_map.mp ss
      have v:=valid X;have sz:=complementSize nd v;have ox:=(anchoredSize v).2.2.length_le
      have sx:(a::l).length=X.val.length+(rest (a::l) X.val).length:=by
        have non:=List.length_pos_of_mem (anchoredSize v).2.1;simp only [List.length_cons] at ox ⊢;omega
      have rg:=rankJoin (incl X) L R (anchoredSize v).2.1 (memConn.mp ml) sx
      have sp:=activeJoin nd (insideND X nd) (incl X) L R
      have rec:=ih _ (show (rest (a::l) X.val).length<(a::l).length by simp;omega) _ rfl (outsideND X nd) R
      obtain ⟨left,me⟩:=rootCap L;obtain ⟨right,mr⟩:=rec
      rw [sp,rg];exact ⟨by omega,fun h=>matchingJoin _ _ _ (me (by omega)) (mr (by omega))⟩
theorem actualSupportRank{u:List V}(nd:u.Nodup){G:Graph V}(s:Simple G)(sp:Supported G u):
    (supportKey u G).length≤2*graphRank G u ∧ ((supportKey u G).length=2*graphRank G u→MatchingEdges G):=supportRankCore _ _ rfl nd (liftPlain s sp)
#print axioms actualSupportRank
end A5.Components
