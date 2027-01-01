import A5MatchingFactorial
namespace A5.Components
variable {V:Type} [DecidableEq V]
theorem bridgeRankDrop (H:Host V){G:Graph V}(sg:Simple G){a b:V}(br:Bridge G a b):
    graphRank (dropEdge G a b) H.all+1=graphRank G H.all:=by
  let D:=dropEdge G a b;have sd:=simpleDrop sg a b
  let c:=classes G H.all;let t:=classes D H.all
  have base:Wide G c:=(wideClass H sg c).mpr (Nat.le_refl _)
  have gain:c+1≤t:=(wideClass H sd (c+1)).mp (gainOne br base)
  have lead:Wide D ((t-1)+1):=(wideClass H sd _).mpr (by change t-1+1≤t;omega)
  have upper:t-1≤c:=(wideClass H sg _).mp (lostAtMostOne lead)
  have lim:t≤H.all.length:=classesLe sd _
  change H.all.length-t+1=H.all.length-c;omega
theorem smallResidualA(H:Host V){G:Graph V}(sg:Simple G){a b:V}(br:Bridge G a b)(rk:graphRank G H.all=3)
    (notMatch:¬MatchingEdges (dropEdge G a b)):TestA G 3:=by
  classical
  let D:=dropEdge G a b;let S:=supportKey H.all D;have sd:=simpleDrop sg a b
  have minus:=bridgeRankDrop H sg br
  have lo:graphRank D H.all=2:=by change graphRank D H.all+1=graphRank G H.all at minus;omega
  have sem:=actualSupportRank H.nd sd (fun x y _=>⟨H.full x,H.full y⟩)
  have up:S.length≤3:=by
    have bound:=sem.1;have notEq:S.length≠2*graphRank D H.all:=fun t=>notMatch (sem.2 t)
    change S.length≤2*graphRank D H.all at bound;omega
  have path:∃x y z,D x y ∧ D x z ∧ y≠z:=by
    apply Classical.byContradiction;intro none;apply notMatch
    intro x y z e f;exact Classical.byContradiction (fun ne=>none ⟨x,y,z,e,f,ne⟩)
  obtain ⟨x,y,z,xy,xz,yz⟩:=path
  have ne:x≠y:=fun h=>sd.1 _ (h ▸ xy);have ne':x≠z:=fun h=>sd.1 _ (h ▸ xz)
  have nd:[x,y,z].Nodup:=by simp [ne,ne',yz]
  have live(i:V):i∈S ↔ Active D i:=by simp [S,supportLive,H.full]
  have sub:[x,y,z]⊆S:=by
    intro i m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with e|e|e
    · exact (live _).mpr ⟨y,e.symm ▸ xy⟩
    · exact (live _).mpr ⟨x,e.symm ▸ sd.2 x y xy⟩
    · exact (live _).mpr ⟨x,e.symm ▸ sd.2 x z xz⟩
  have card:[x,y,z].length=S.length:=by have n:=size_le nd sub;change 3≤S.length at n;change 3=S.length;omega
  have cov:=fullBySize nd (show S.Nodup from H.nd.filter _) sub card
  have supported:Supported D [x,y,z]:=fun i j e=>⟨cov i ((live _).mpr ⟨j,e⟩),cov j ((live _).mpr ⟨i,sd.2 _ _ e⟩)⟩
  refine ⟨a,b,[x,y,z],br,nd,rfl,supported,?_⟩
  intro f inv i j mi mj;have a:=inv x y xy;have b:=inv x z xz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mi mj
  rcases mi with rfl|rfl|rfl <;> rcases mj with rfl|rfl|rfl <;> simp_all
#print axioms bridgeRankDrop
#print axioms smallResidualA
end A5.Components
