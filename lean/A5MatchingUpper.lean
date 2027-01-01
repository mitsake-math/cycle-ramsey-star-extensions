import A5FiberProfile
namespace A5
namespace Fib
variable {V:Type} [DecidableEq V] {G F:Graph V}

omit [DecidableEq V] in
theorem countCongrOn (l:List V) (eq:∀x,x∈l → ∀y,y∈l → (F x y ↔ G x y)) : edgeCount F l=edgeCount G l:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change degOn F a l+edgeCount F l=degOn G a l+edgeCount G l
    rw [ih (fun x mx y my=>eq x (by simp [mx]) y (by simp [my]))]
    apply congrArg (fun z=>z+edgeCount G l);apply congrArg List.length;apply List.filter_congr
    intro b mb;simp only [flagEdge,decide_eq_decide];exact eq a (by simp) b (by simp [mb])

theorem deletedEdgeCost (H:Host V) (sf:Simple F) {a b:V} (edge:F a b):
    edgeCount F H.all=edgeCount (dropEdge F a b) H.all+1:=by
  let W:=(H.all.erase a).erase b
  have ne:a≠b:=fun eq=>sf.1 b (eq ▸ edge)
  have mb:b∈H.all.erase a:=H.nd.mem_erase_iff.mpr ⟨Ne.symm ne,H.full _⟩
  have pm: H.all.Perm (a::b::W):=(List.perm_cons_erase (H.full a)).trans ((List.perm_cons_erase mb).cons a)
  have away (y:V) (m:y∈W):y≠a ∧ y≠b:=by
    obtain ⟨nb,m⟩:=(H.nd.erase a).mem_erase_iff.mp m;exact ⟨(H.nd.mem_erase_iff.mp m).1,nb⟩
  let D:=dropEdge F a b
  have eq (x y:V) (m:y∈W) : F x y ↔ D x y:=by
    refine ⟨fun e=>⟨e,?_⟩,fun e=>e.1⟩
    rintro (⟨_,r⟩|⟨_,r⟩);exact (away y m).2 r;exact (away y m).1 r
  have ec:=countCongrOn (F:=F) (G:=D) W (fun _ _ y m=>eq _ y m)
  have d (x:V):degOn F x W=degOn D x W:=by
    apply congrArg List.length;apply List.filter_congr;intro y m;simp only [flagEdge,decide_eq_decide];exact eq _ _ m
  have drop:¬D a b:=fun e=>e.2 (.inl ⟨rfl,rfl⟩)
  rw [edgesPerm F sf pm,edgesPerm (dropEdge F a b) (simpleDrop sf _ _) pm]
  change degOn F a (b::W)+(degOn F b W+edgeCount F W)=degOn D a (b::W)+(degOn D b W+edgeCount D W)+1
  rw [degCons,degCons,d,d,ec];simp [flagEdge,edge,drop];omega

theorem profileFromWide (H:Host V) (sg:Simple G) {p m q:Nat} (M:MatchingSlots F p) (I:List (Fin p)) (ni:I.Nodup)
    (surv:p≤I.length+1) (kept:∀i,i∈I → G (M.left i) (M.right i)) (wide:Wide G q) (order:H.all.length≤q+m) :
    ∃w:List Nat,w.sum+w.length≤m ∧ 2*p≤w.sum+2*w.length+2 ∧ edgeCount G H.all≤(w.map (fun z=>pairsN (z+2))).sum :=by
  obtain ⟨f,R,inv,nr,sep,rsize⟩:=wide
  let L:=labels f H.all
  let s (t:V):=(fiber f H.all t).length
  have rr:=injection nr f (w:=L) sep (fun i _=>(labelsMem ..).mpr ⟨i,H.full _,rfl⟩)
  have pos (i:V) (mi:i∈L):0<s i:=by
    obtain ⟨t,mt,ft⟩:=(labelsMem ..).mp mi
    exact List.length_pos_of_mem (fiberMem.mpr ⟨mt,ft⟩)
  obtain ⟨sz,cost,mass⟩:=profileSums s L pos
  have tot:sumOn L s=H.all.length:=sumFiberSizes .. 
  have b:=survivingMatchingVertices H M I ni surv f (fun i mi=>inv _ _ (kept i mi))
  rw [sizableVertices] at b
  change 2*p≤sumOn L (fun t=>if 2≤s t then s t else 0)+2 at b
  have edges:=fiberDensity sg inv H.all
  change edgeCount G H.all≤sumOn L (fun i=>pairsN (s i)) at edges
  exact ⟨profile s L,by omega,by omega,by omega⟩

/-- The actual graph upper bound in the matching-number extremal formula. -/
theorem matchingEdgeUpper (H:Host V) (sf:Simple F) {n k p:Nat} (hk:3≤k) (hn:2*k≤n)
    (order:H.all.length=n-1+(k-1)) (rank:RankTest F (n-2)) (M:MatchingSlots F p) :
    let m:=k-1
    let j:=max 1 (2*p-2-m)
    edgeCount F H.all≤pairsN (m-j+2)+j :=by
  intro m j
  have room:H.all.length≤(n-2+1)+m:=by dsimp [m];omega
  have ex := (rankCriterion F (n-2)).mpr rank
  rcases ex with w|⟨a,b,edge,w⟩
  · let I:=List.finRange p
    obtain ⟨ls,bd,s,c⟩:=profileFromWide H sf M I (finiteHost p).nd (by simp [I]) (fun i _=>M.edge i) w room
    exact matchingProfileCost ls bd s (by omega) (by dsimp [m];omega)
  · obtain ⟨I,ni,sz,kept⟩:=dropMatchingIndices M a b
    obtain ⟨ls,bd,s,c⟩:=profileFromWide H (simpleDrop sf a b) M I ni sz (fun i mi=>⟨M.edge i,kept i mi⟩) w room
    have e:=deletedEdgeCost H sf edge
    exact matchingProfileCost ls bd s (by omega) (by dsimp [m];omega)
#print axioms matchingEdgeUpper
end Fib
end A5

