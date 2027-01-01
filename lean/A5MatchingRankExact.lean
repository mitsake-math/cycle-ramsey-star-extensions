import A5MatchingDegree
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
theorem rootMatchingRank {u:List V}(nd:u.Nodup)(t:Tmpl u)(co:ConnectedOn t.red u)(mt:MatchingEdges t.red):
    (supportKey u t.red).length=2*(u.length-1):=by
  classical
  have hi:=connectedMatchingCap t.sr mt nd co
  by_cases small:u.length≤1
  · have h:=(rootCap t).1;omega
  · have every(x:V)(mx:x∈u):Active t.red x:=by
      have ex:∃y∈u,x≠y:=by
        apply Classical.byContradiction;intro none
        have sub:u⊆[x]:=by intro y my;have e:x=y:=Classical.byContradiction (fun ne=>none ⟨y,my,ne⟩);simp [e]
        have sz:=size_le nd sub;simp at sz;omega
      obtain ⟨y,my,n⟩:=ex
      exact ⟨y,(walkMatching t.sr mt ((connectedIff t.sr _).mp co x y mx my)).resolve_left n⟩
    have eq:supportKey u t.red=u:=by apply List.filter_eq_self.mpr;intro x mx;simpa using every x mx
    rw [eq];omega
theorem matchingRankCore(n:Nat):∀u:List V,u.length=n→u.Nodup→∀t:Tmpl u,
    MatchingEdges t.red→(supportKey u t.red).length=2*graphRank t.red u:=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro u le nd t matchG;cases u with
    | nil=>simp [supportKey,graphRank]
    | cons a l=>
      cases le;have m: t∈(keysOf a l).attach.flatMap (cell nd):=(decomposition nd).mem_iff.mpr (allMem nd t)
      obtain ⟨X,_,h⟩:=List.mem_flatMap.mp m;obtain ⟨L,ml,ss⟩:=List.mem_flatMap.mp h;obtain ⟨R,_,rfl⟩:=List.mem_map.mp ss
      have v:=valid X;have sz:=complementSize nd v;have ox:=(anchoredSize v).2.2.length_le
      have sx:(a::l).length=X.val.length+(rest (a::l) X.val).length:=by
        have non:=List.length_pos_of_mem (anchoredSize v).2.1;simp only [List.length_cons] at ox ⊢;omega
      have conn:=memConn.mp ml
      have rg:=rankJoin (incl X) L R (anchoredSize v).2.1 conn sx
      have sp:=activeJoin nd (insideND X nd) (incl X) L R
      have lm:MatchingEdges L.red:=fun x y z e g=>matchG x y z (.inl e) (.inl g)
      have rm:MatchingEdges R.red:=fun x y z e g=>matchG x y z (.inr e) (.inr g)
      have rec:=ih _ (show (rest (a::l) X.val).length<(a::l).length by simp;omega) _ rfl (outsideND X nd) R rm
      have c:ConnectedOn L.red X.val:=(connectedIff L.sr _).mpr (fun i j mi mj=>((conn i mi).flip L.sr).concat (conn j mj))
      rw [sp,rg,rec,rootMatchingRank (insideND X nd) L c lm];omega
theorem matchingRankExact{u:List V}(nd:u.Nodup){G:Graph V}(sg:Simple G)(sp:Supported G u)(mt:MatchingEdges G):
    (supportKey u G).length=2*graphRank G u:=matchingRankCore _ _ rfl nd (liftPlain sg sp) mt
theorem matchingBridge{G:Graph V}(sg:Simple G)(mt:MatchingEdges G){a b:V}(e:G a b):Bridge G a b:=by
  refine (bridgeIff sg a b).mpr ⟨e,?_⟩;intro w
  rcases walkMatching (simpleDrop sg a b) (dropMatching mt a b) w with same|other
  · exact sg.1 b (same ▸ e)
  · exact other.2 (.inl ⟨rfl,rfl⟩)
theorem maxMatchFeasible(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n<3*k)){G:Graph V}(sg:Simple G)(mt:MatchingEdges G)(sz:(supportKey H.all G).length=2*k):
    Feasible G n k:=by
  have rank:=matchingRankExact H.nd sg (fun x y _=>⟨H.full x,H.full y⟩) mt
  have pos:0<(supportKey H.all G).length:=by omega
  obtain ⟨x,mx⟩:=List.exists_mem_of_length_pos pos;obtain ⟨y,e⟩:=((supportLive ..).mp mx).2
  exact (rankFeasibility H sg hk hn ord range).mpr (.inr ⟨by omega,x,y,matchingBridge sg mt e⟩)
#print axioms matchingRankExact
#print axioms maxMatchFeasible
end A5.Components
