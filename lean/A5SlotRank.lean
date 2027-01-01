import A5SingleComponentRank
namespace A5.Components
variable {V:Type} [DecidableEq V]
theorem bridgeAtLeaf{G:Graph V}(sg:Simple G){a b:V}(e:G a b)(l:∀z,G a z→z=b):Bridge G a b:=
  (leafResidual sg e l (l:=[]) (by simp) (fun _ _ i _ m _=>False.elim (List.not_mem_nil m))).1
theorem testBBridged(H:Host V){G:Graph V}(sg:Simple G){k:Nat}(hk:2≤k)(t:TestB G k):BridgedR H G k:=by
  classical
  obtain ⟨a,b,c,d,S,nd,le,ao,_,coff,_,ac,ad,e,g,su,co⟩:=t
  let D:=dropEdge G a b;let R:=dropEdge D c d
  have sd:=simpleDrop sg a b
  have gd:D c d:=⟨g,fun p=>p.elim (fun h=>ac h.1.symm) (fun h=>ad h.2.symm)⟩
  have first:Bridge G a b:=by
    apply bridgeAtLeaf sg e;intro z ez;by_cases q:Pair a b a z
    · rcases q with p|p;exact p.2;exact False.elim (sg.1 _ (p.1 ▸ e))
    · have r:¬Pair c d a z:=fun p=>p.elim (fun t=>ac t.1) (fun t=>ad t.1)
      exact False.elim (ao (su a z ⟨⟨ez,q⟩,r⟩).1)
  have second:Bridge D c d:=by
    apply bridgeAtLeaf sd gd;intro z ez;by_cases q:Pair c d c z
    · rcases q with p|p;exact p.2;exact False.elim (sg.1 _ (p.1 ▸ g))
    · exact False.elim (coff (su c z ⟨ez,q⟩).1)
  have rank:=rankSingleComponent H (simpleDrop sd c d) nd (by omega) su co
  have r:=bridgeRankDrop H sd second;have d:=bridgeRankDrop H sg first
  change graphRank R H.all=S.length-1 at rank
  change graphRank R H.all+1=graphRank D H.all at r
  change graphRank D H.all+1=graphRank G H.all at d
  refine ⟨?_,a,b,first⟩;rw [←d,←r,rank,le];omega
theorem slotExactly(H:Host V){G:Graph V}(sg:Simple G){k:Nat}(hk:3≤k):
    InSlot H G k ↔ TestA G k ∨ TestB G k:=by
  constructor
  · exact And.right
  · intro h;exact ⟨h.elim (testABridged H sg (by omega)) (testBBridged H sg (by omega)),h⟩
#print axioms testBBridged
#print axioms slotExactly
end A5.Components
