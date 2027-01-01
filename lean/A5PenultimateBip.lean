import A5BipLengths
namespace A5
set_option grind.warning false
variable {V:Type} [DecidableEq V] {G:Graph V}
theorem closeSpansEdge {a b:V} {S U:List V} (ns:S.Nodup) (ss:S⊆U) (p:Spans G S a b) (ba:G b a) (big:3≤S.length) :
    Nonempty (Cycle (OnSet G U) S.length) :=by
  obtain ⟨l,ch,n,cov⟩:=p
  have sub:(a::b::l)⊆S:=fun _ m=>(cov _).mp m
  have eq:=(permSameLength n sub (Nat.le_antisymm (size_le n sub) (size_le ns (fun _ m=>(cov _).mpr m)))).length_eq
  have ba':OnSet G U b a:=⟨ss (sub (by simp)),ss (sub (by simp)),ba⟩
  have ctr:=chainAdd (chainOnSupport ch (fun _ m=>ss (sub m))) (w:=[]) (show Chain (OnSet G U) b [] a from ba')
  apply closeChain (a:=a) (l:=l++[b]) _ _ big ctr
  · obtain ⟨an,tmp⟩:=List.nodup_cons.mp n;obtain ⟨bn,nl⟩:=List.nodup_cons.mp tmp
    simp only [List.mem_cons,not_or] at an
    exact List.nodup_cons.mpr ⟨by simp [an.1,an.2],List.pairwise_append.mpr ⟨nl,by simp,by
      intro i mi j mj; simp at mj;subst j;intro e;exact bn (e ▸ mi)⟩⟩
  · simp at eq ⊢;omega

theorem pancyclicBipDeletion (sg:Simple G) {U:List V} (nu:U.Nodup) {u:V} (mu:u∈U) (non:¬BipartiteOn (OnSet G U))
    (dense:(U.length-1)*(U.length-1)+4<4*edgeCount G U)
    (sden:((U.erase u).length-1)*((U.erase u).length-1)+4<4*edgeCount G (U.erase u))
    (bip:BipartiteOn (OnSet G (U.erase u))) (ham:Cycle (OnSet G (U.erase u)) (U.erase u).length)
    {d:Nat} (lo:3≤d) (hi:d≤U.length): Nonempty (Cycle (OnSet G U) d) :=by
  by_cases eq:d=3
  · exact eq ▸ brandtTriangle sg nu non dense
  obtain ⟨f,col⟩:=bip
  let W:=U.erase u
  let A:=W.filter (fun t=>decide (f t=true)); let B:=W.filter (fun t=>decide (f t=false))
  have memA (t:V) : t∈A ↔ t∈W ∧ f t=true:=by simp [A]
  have memB (t:V) : t∈B ↔ t∈W ∧ f t=false:=by simp [B]
  have perm:(A++B).Perm W:=by simpa [A,B] using List.filter_append_perm f W
  have l:=perm.length_eq;rw [List.length_append] at l
  have la:=bipMarkedCycleBound ham f col true u
  have lb:=bipMarkedCycleBound ham f col false u
  change W.length≤2*A.length at la;change W.length≤2*B.length at lb
  have same:A.length=B.length:=by omega
  have sa:A.Nodup:=(nu.erase u).filter _;have sb:B.Nodup:=(nu.erase u).filter _
  have ia : IndependentOn G A:=fun i mi j mj e=>col i j ⟨((memA _).mp mi).1,((memA _).mp mj).1,e⟩ (((memA _).mp mi).2.trans ((memA _).mp mj).2.symm)
  have ib : IndependentOn G B:=fun i mi j mj e=>col i j ⟨((memB _).mp mi).1,((memB _).mp mj).1,e⟩ (((memB _).mp mi).2.trans ((memB _).mp mj).2.symm)
  have dis (t:V) (m:t∈A) (h:t∈B):False:=Bool.noConfusion (((memA _).mp m).2.symm.trans ((memB _).mp h).2)
  have budget:=bipMissingBudget (a:=A.length) (m:=B.length) (e:=edgeCount G (A++B)) (by omega) (bipEdgesPlusMissing ia ib)
    (by rw [l,edgesPerm G sg perm];exact sden)
  have sub : A++B⊆U:=fun _ m=>List.mem_of_mem_erase (perm.mem_iff.mp m)
  have out : u∉A++B:=fun m=>nu.not_mem_erase (perm.mem_iff.mp m)
  have len:W.length=U.length-1:=List.length_erase_of_mem mu
  obtain ⟨a,ma,av,ua⟩:=neighborsEachColour sg nu non f col true
  obtain ⟨b,mb,bv,ub⟩:=neighborsEachColour sg nu non f col false
  have ma':=(memA _).mpr ⟨ma,av⟩;have mb':=(memB _).mpr ⟨mb,bv⟩
  have paths {x:V} (mx:x∈A) := balancedPathsOfLength sg sa sb dis ia ib same (by omega) mx mb' (r:=d/2) (by omega) (by omega)
  by_cases parity:d%2=0
  · obtain ⟨x,mx,_,all⟩:=universalSpare sa ma' (G:=G) (B:=B) (by omega)
    obtain ⟨T,nT,sT,lT,p⟩:=paths mx
    have cy:=closeSpansEdge nT (fun _ m=>sub (sT m)) p (sg.2 _ _ (all b mb')) (by omega)
    rwa [show T.length=d by omega] at cy
  · obtain ⟨T,nT,sT,lT,p⟩:=paths ma'
    have cy:=closeSpansOutside nT (fun _ m=>sub (sT m)) mu (fun m=>out (sT m)) ua (sg.2 _ _ ub) p
    rwa [show T.length+1=d by omega] at cy
#print axioms pancyclicBipDeletion
end A5

