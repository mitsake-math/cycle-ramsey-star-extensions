import A5BlockCells
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
theorem blockFamilyIff{X:List V}(nd:X.Nodup)(k:Nat)(len:X.length=k+2)(hk:3≤k)(G:Graph V):
    (∃Y,Y∈subs X 2 ∧ BlockCell G X Y) ↔ G∈activeWhere (fun g=>CoreAndEdge g k) X:=by
  classical
  rw [activeWhereIff _ X nd]
  constructor
  · rintro ⟨Y,m,a,b,rfl,sg,eb⟩
    let S:=rest X [a,b];obtain ⟨ns,ls⟩:=restTwoFacts nd m
    have lm:S.length=k:=by change (rest X [a,b]).length=k;omega
    have ao:a∉S:=fun p=>(restIff.mp p).2 (by simp);have bo:b∉S:=fun p=>(restIff.mp p).2 (by simp)
    have inc: [a,b]⊆X:=(subsSound m).1.subset;have am:a∈X:=inc (by simp);have bm:b∈X:=inc (by simp)
    have mem(x:V):Active G x ↔ x∈X:=by
      rw [edgeOnSupport sg ns (by omega) eb]
      constructor
      · intro p;rcases List.mem_cons.mp p with rfl|p;exact am
        rcases List.mem_cons.mp p with rfl|p;exact bm;exact (restIff.mp p).1
      · intro p;by_cases xa:x=a;exact List.mem_cons.mpr (.inl xa)
        apply List.mem_cons_of_mem;by_cases xb:x=b;exact List.mem_cons.mpr (.inl xb)
        exact List.mem_cons_of_mem _ (restIff.mpr ⟨p,by simp [xa,xb]⟩)
    exact ⟨sg,fun x y e=>⟨(mem _).mp ⟨_,e⟩,(mem _).mp ⟨_,sg.2 _ _ e⟩⟩,fun x m=>(mem x).mpr m,
      a,b,S,ns,lm,ao,bo,eb.1,eb.2.2,eb.2.1⟩
  · rintro ⟨sg,su,ac,a,b,S,ns,ls,ao,bo,e,cl,co⟩
    have eb:EdgeOnBlock G S a b:=⟨e,co,cl⟩
    have ne:a≠b:=fun q=>sg.1 _ (q ▸ e)
    have am:a∈X:=(su _ _ e).1;have bm:b∈X:=(su _ _ e).2
    obtain ⟨Y,my,form⟩:=pairSubset nd am bm ne
    have ymem(x:V):x∈Y ↔ x=a ∨ x=b:=by rcases form with f|f <;> simp [f,or_comm]
    have ism(x:V):x∈X ↔ x∈a::b::S:=(supportGraphIff su ac x).symm.trans (edgeOnSupport sg ns (by omega) eb x)
    have restm(x:V):x∈S ↔ x∈rest X Y:=by
      rw [restIff,ymem,ism];simp only [List.mem_cons]
      constructor
      · intro m;exact ⟨.inr (.inr m),fun p=>p.elim (fun h=>ao (h ▸ m)) (fun h=>bo (h ▸ m))⟩
      · rintro ⟨h,nn⟩;rcases h with h|h|h;exact False.elim (nn (.inl h));exact False.elim (nn (.inr h));exact h
    have bp:=edgeBlockMove restm eb
    refine ⟨Y,my,?_⟩;rcases form with eq|eq
    · exact ⟨a,b,eq,sg,bp⟩
    · exact ⟨b,a,eq,sg,edgeBlockSwap sg bp⟩
theorem edgeFixedCard{X:List V}(nd:X.Nodup)(k:Nat)(len:X.length=k+2)(hk:3≤k):
    (activeWhere (fun G=>CoreAndEdge G k) X).length=binom (k+2) 2*ordinaryC k:=by
  classical
  let S:=subs X 2
  let w:=fun y:{Y // Y∈S}=>makeBlockCell nd k len hk y.property
  let f:=fun y:{Y // Y∈S}=>(w y).choose
  have nf(y:{Y // Y∈S}):(f y).Nodup:=(w y).choose_spec.1
  have eq(y:{Y // Y∈S})(G:Graph V):G∈f y ↔ BlockCell G X y.val:=(w y).choose_spec.2.2 G
  have sz(y:{Y // Y∈S}):(f y).length=ordinaryC k:=(w y).choose_spec.2.1
  let F:=S.attach.flatMap f
  have nF:F.Nodup:=by
    apply List.pairwise_flatMap.mpr;refine ⟨fun y _=>nf y,?_⟩;apply (attachUnique (subsNodup nd _)).imp
    intro y z ne G g D d h;subst D;exact ne (Subtype.ext (blockCellUnique nd (by omega) y.property z.property ((eq y G).mp g) ((eq z G).mp d)))
  have mem(G:Graph V):G∈F ↔ G∈activeWhere (fun G=>CoreAndEdge G k) X:=by
    rw [←blockFamilyIff nd k len hk G];constructor
    · intro p;obtain ⟨y,_,g⟩:=List.mem_flatMap.mp p;exact ⟨y.val,y.property,(eq y G).mp g⟩
    · rintro ⟨Y,m,p⟩;exact List.mem_flatMap.mpr ⟨⟨Y,m⟩,List.mem_attach ..,(eq _ G).mpr p⟩
  have card:F.length=(activeWhere (fun G=>CoreAndEdge G k) X).length:=Nat.le_antisymm (size_le nF (fun x m=>(mem x).mp m)) (size_le ((activeND X).filter _) (fun x m=>(mem x).mpr m))
  rw [←card];change (S.attach.flatMap f).length=_;rw [flatLen];simp only [sz,cartConst,List.length_attach];rw [subsCount,len]
theorem edgeCoreTotal(H:Host V)(k:Nat)(hk:3≤k):
    countS (allGraphs H.all H.nd) (fun G=>CoreAndEdge G k)=binom H.all.length (k+2)*(binom (k+2) 2*ordinaryC k):=by
  classical
  apply countSupportFactor
  · intro G sg h;obtain ⟨a,b,S,ns,len,ao,bo,e,cl,co⟩:=h
    have ne:a≠b:=fun p=>sg.1 _ (p ▸ e)
    have nd:(a::b::S).Nodup:=List.nodup_cons.mpr ⟨by simp [ao,ne],List.nodup_cons.mpr ⟨bo,ns⟩⟩
    have eq(x:V):x∈supportKey H.all G ↔ x∈a::b::S:=by
      simp only [supportLive,H.full,true_and];exact edgeOnSupport sg ns (by omega) ⟨e,co,cl⟩ x
    have same:=Nat.le_antisymm (size_le (show (supportKey H.all G).Nodup from H.nd.filter _) (fun x m=>(eq x).mp m)) (size_le nd (fun x m=>(eq x).mpr m))
    simpa [len] using same
  · intro X m;exact edgeFixedCard ((subsSound m).1.nodup H.nd) k (subsSound m).2 hk
#print axioms edgeCoreTotal
end A5.Components
