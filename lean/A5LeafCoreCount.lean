import A5SupportFactor
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
def leafNumber(j:Nat):Nat:=((ordinaryC j:Int)-diffTable (fun i=>(fixedLeafNumber j i:Int)) j 0).toNat
theorem leafActual(X:List V)(nd:X.Nodup)(large:3≤X.length):countS (allGraphs X nd) (fun G=>ConnectedOn G X ∧ ∃x,x∈X ∧ LeafAt G x)=leafNumber X.length:=by
  simpa [leafNumber] using congrArg Int.toNat (leafUnionCount X nd large)
theorem leafDescription{G:Graph V}(sg:Simple G)(k:Nat):LeafCore G k ↔ ∃S:List V,S.Nodup ∧ S.length=k+1 ∧
    Supported G S ∧ ConnectedOn G S ∧ ∃x,x∈S ∧ LeafAt G x:=by
  classical
  constructor
  · rintro ⟨a,b,l,nd,len,off,bi,e,lf,su,co⟩;exact ⟨a::l,List.nodup_cons.mpr ⟨off,nd⟩,by simp [len],su,co,a,List.mem_cons_self,b,e,lf⟩
  · rintro ⟨S,nd,len,su,co,a,am,b,e,uni⟩
    have be:b∈S:=(su _ _ e).2
    have ba:b≠a:=fun q=>sg.1 _ (q ▸ e)
    let l:=S.erase a;have off:a∉l:=nd.not_mem_erase
    have eq(x:V):x∈a::l ↔ x∈S:=by
      constructor
      · intro m;rcases List.mem_cons.mp m with rfl|m;exact am;exact List.mem_of_mem_erase m
      · intro m;by_cases xa:x=a;exact List.mem_cons.mpr (.inl xa);exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne xa).mpr m)
    have le:l.length=k:=by change (S.erase a).length=k;rw [List.length_erase_of_mem am,len];omega
    exact ⟨a,b,l,nd.erase _,le,off,(List.mem_erase_of_ne ba).mpr be,e,uni,
      fun x y xy=>⟨(eq _).mpr (su _ _ xy).1,(eq _).mpr (su _ _ xy).2⟩,
      fun f h x y xm ym=>co f h x y ((eq _).mp xm) ((eq _).mp ym)⟩
omit [DecidableEq V] in
theorem supportGraphIff{G:Graph V}{S:List V}(su:Supported G S)(ac:NoIsolates G S)(x:V):Active G x ↔ x∈S:=
  ⟨fun ⟨y,e⟩=>(su x y e).1,fun m=>ac x m⟩
theorem leafCoreTotal(H:Host V)(k:Nat)(hk:2≤k):
    countS (allGraphs H.all H.nd) (fun G=>LeafCore G k)=binom H.all.length (k+1)*leafNumber (k+1):=by
  classical
  apply countSupportFactor
  · intro G sg p
    obtain ⟨S,nd,sl,su,co,_⟩:=(leafDescription sg k).mp p
    have ac:=connectedNoIsolated sg nd (by omega) co
    have mem(x:V):x∈supportKey H.all G ↔ x∈S:=by simp [supportLive,H.full,supportGraphIff su ac]
    have eq:=(Nat.le_antisymm (size_le (show (supportKey H.all G).Nodup from H.nd.filter _) (fun x m=>(mem x).mp m)) (size_le nd (fun x m=>(mem x).mpr m)));exact eq.trans sl
  · intro X mx;obtain ⟨sub,len⟩:=subsSound mx;have nd:=sub.nodup H.nd
    let P:=fun G:Graph V=>ConnectedOn G X ∧ ∃x,x∈X ∧ LeafAt G x
    have c:=leafActual X nd (by omega)
    have lookup(G:Graph V):G∈activeWhere (fun G=>LeafCore G k) X ↔ G∈allGraphs X nd ∧ P G:=by
      rw [activeWhereIff _ X nd,allGraphsIff];constructor
      · rintro ⟨sg,su,ac,h⟩;obtain ⟨S,ns,sl,us,cs,x,xm,lf⟩:=(leafDescription sg k).mp h
        have qs:=connectedNoIsolated sg ns (by omega) cs
        have eq(z:V):z∈X ↔ z∈S:=(supportGraphIff su ac z).symm.trans (supportGraphIff us qs z)
        exact ⟨⟨sg,su⟩,fun f inv i j mi mj=>cs f inv i j ((eq _).mp mi) ((eq _).mp mj),x,(eq x).mpr xm,lf⟩
      · rintro ⟨⟨sg,su⟩,co,lf⟩;exact ⟨sg,su,connectedNoIsolated sg nd (by omega) co,(leafDescription sg k).mpr ⟨X,nd,len,su,co,lf⟩⟩
    have s:=countByEnumeration _ (allGraphsSize nd).1 P _ ((activeND X).filter _) lookup
    exact s.symm.trans (c.trans (congrArg leafNumber len))
#print axioms leafCoreTotal
end A5.Components
