import A5GlobalEdgeCount
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
theorem exactSupportSize(H:Host V){G:Graph V}{S:List V}(nd:S.Nodup)(eq:∀x,Active G x ↔ x∈S):
    (supportKey H.all G).length=S.length:=by
  classical
  have m(x:V):x∈supportKey H.all G ↔ x∈S:=by simp [supportLive,H.full,eq]
  exact Nat.le_antisymm (size_le (show (supportKey H.all G).Nodup from H.nd.filter _) (fun x t=>(m x).mp t)) (size_le nd (fun x t=>(m x).mpr t))
theorem AShapeSizes(H:Host V){G:Graph V}(sg:Simple G)(k:Nat)(hk:3≤k):
    (LeafCore G k→(supportKey H.all G).length=k+1) ∧ (CoreAndEdge G k→(supportKey H.all G).length=k+2):=by
  constructor
  · intro p;obtain ⟨S,nd,len,su,c,_⟩:=(leafDescription sg k).mp p
    exact (exactSupportSize H nd (supportGraphIff su (connectedNoIsolated sg nd (by omega) c))).trans len
  · rintro ⟨a,b,S,ns,len,ao,bo,e,cl,co⟩
    have ne:a≠b:=fun t=>sg.1 _ (t ▸ e)
    have nd:(a::b::S).Nodup:=List.nodup_cons.mpr ⟨by simp [ao,ne],List.nodup_cons.mpr ⟨bo,ns⟩⟩
    simpa [len] using exactSupportSize H nd (edgeOnSupport sg ns (by omega) (show EdgeOnBlock G S a b from ⟨e,co,cl⟩))
def numberA(N k:Nat):Nat:=binom N (k+1)*leafNumber (k+1)+binom N (k+2)*(binom (k+2) 2*ordinaryC k)
theorem testACount(H:Host V)(k:Nat)(hk:3≤k):
    countS (allGraphs H.all H.nd) (fun G=>TestA G k)=numberA H.all.length k:=by
  classical
  let F:=allGraphs H.all H.nd
  have e:countS F (fun G=>TestA G k)=countS F (fun G=>LeafCore G k ∨ CoreAndEdge G k):=
    countEq F _ _ (fun G m=>testAShapes ((allGraphsIff H.nd G).mp m).1 k)
  have d:=countSplit F (fun G=>LeafCore G k) (fun G=>CoreAndEdge G k) (fun G m p q=>by
    have t:=AShapeSizes H ((allGraphsIff H.nd G).mp m).1 k hk;have x:=t.1 p;have y:=t.2 q;omega)
  apply e.trans;apply d.trans;dsimp only [F,numberA];rw [leafCoreTotal H k (by omega),edgeCoreTotal H k hk]
#print axioms testACount
end A5.Components
