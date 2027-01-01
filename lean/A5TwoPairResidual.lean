import A5RankTwoRemoval
namespace A5.Components
variable {V:Type} [DecidableEq V]
theorem matchingFourShape(H:Host V){D:Graph V}(s:Simple D)(m:MatchingEdges D)(sz:(supportKey H.all D).length=4):
    ∃p q r t,[p,q,r,t].Nodup ∧ ∀i j,D i j ↔ Pair p q i j ∨ Pair r t i j:=by
  classical
  let S:=supportKey H.all D;have nd:S.Nodup:=H.nd.filter _
  have live(x:V):x∈S ↔ Active D x:=by simp [S,supportLive,H.full]
  obtain ⟨p,mp⟩:=List.exists_mem_of_length_pos (l:=S) (by change 0<(supportKey H.all D).length;omega)
  obtain ⟨q,pq⟩:=(live p).mp mp;have qp:=s.2 _ _ pq
  have ne:p≠q:=fun e=>s.1 _ (e ▸ pq)
  have mq:q∈S:=(live q).mpr ⟨p,qp⟩
  have ex:∃r∈S,r∉[p,q]:=by
    apply Classical.byContradiction;intro no
    have sub:S⊆[p,q]:=fun x mx=>Classical.byContradiction (fun n=>no ⟨x,mx,n⟩)
    have c:=size_le nd sub;change S.length≤2 at c;change S.length=4 at sz;omega
  obtain ⟨r,mr,er⟩:=ex;have ro:r≠p ∧ r≠q:=by simpa using er
  obtain ⟨t,rt⟩:=(live r).mp mr;have tr:=s.2 _ _ rt
  have tp:t≠p:=fun e=>ro.2 (m _ _ _ (e ▸ tr) pq)
  have tq:t≠q:=fun e=>ro.1 (m _ _ _ (e ▸ tr) qp)
  have rr:r≠t:=fun e=>s.1 _ (e ▸ rt);have mt:t∈S:=(live t).mpr ⟨r,tr⟩
  have nd4:[p,q,r,t].Nodup:=by simp [ne,Ne.symm ro.1,Ne.symm ro.2,Ne.symm tp,Ne.symm tq,rr]
  have sub:[p,q,r,t]⊆S:=by intro x mx;simp [List.mem_cons] at mx;rcases mx with rfl|rfl|rfl|rfl <;> assumption
  have cover:=fullBySize nd4 nd sub (show [p,q,r,t].length=S.length from sz.symm)
  refine ⟨p,q,r,t,nd4,fun i j=>⟨?_,?_⟩⟩
  · intro e;have h:=cover i ((live i).mpr ⟨j,e⟩);simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with a|a|a|a
    · exact .inl (.inl ⟨a,m _ _ _ (a ▸ e) pq⟩)
    · exact .inl (.inr ⟨a,m _ _ _ (a ▸ e) qp⟩)
    · exact .inr (.inl ⟨a,m _ _ _ (a ▸ e) rt⟩)
    · exact .inr (.inr ⟨a,m _ _ _ (a ▸ e) tr⟩)
  · rintro ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)) <;> assumption
omit [DecidableEq V] in
theorem wedgeA{G:Graph V}(sg:Simple G){x y z u v:V}(distinct:[x,y,z].Nodup)(vout:v∉[x,y,z])(uv:u≠v)
    (shape:∀i j,G i j ↔ Pair x y i j ∨ Pair x z i j ∨ Pair u v i j):TestA G 3:=by
  classical
  let W:=[x,y,z];let D:=dropEdge G u v
  have ndxy:=List.nodup_cons.mp distinct
  have va:v≠x ∧ v≠y ∧ v≠z:=by simpa using vout
  have other {i j:V}(h:Pair x y i j ∨ Pair x z i j):i∈W ∧ j∈W:=by
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [W]
  have residual(i j:V):D i j ↔ Pair x y i j ∨ Pair x z i j:=by
    constructor
    · rintro ⟨e,no⟩;rcases (shape ..).mp e with h|h|h;exact .inl h;exact .inr h;exact False.elim (no h)
    · intro h;have out:=other h
      refine ⟨(shape ..).mpr (h.elim Or.inl (fun e=>.inr (.inl e))),?_⟩
      rintro (⟨_,q⟩|⟨q,_⟩);exact vout (q ▸ out.2);exact vout (q ▸ out.1)
  have ab:= (shape u v).mpr (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  have iso(i:V)(d:D v i):False:=vout (other ((residual ..).mp d)).1
  have br:Bridge G u v:=(bridgeIff sg _ _).mpr ⟨ab,fun p=>uv (isolatedWalk iso (p.flip (simpleDrop sg _ _))).symm⟩
  have xy:D x y:=(residual _ _).mpr (.inl (.inl ⟨rfl,rfl⟩));have xz:D x z:=(residual _ _).mpr (.inr (.inl ⟨rfl,rfl⟩))
  refine ⟨u,v,W,br,distinct,rfl,fun i j h=>other ((residual _ _).mp h),?_⟩
  intro f inv i j mi mj;have a:=inv x y xy;have b:=inv x z xz
  simp only [W,List.mem_cons,List.not_mem_nil,or_false] at mi mj
  rcases mi with rfl|rfl|rfl <;> rcases mj with rfl|rfl|rfl <;> simp_all
#print axioms matchingFourShape
#print axioms wedgeA
end A5.Components
