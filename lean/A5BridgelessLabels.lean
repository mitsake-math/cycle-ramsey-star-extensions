import A5LocalRenaming
namespace A5.Components
variable {V W:Type} [DecidableEq V] [DecidableEq W]
noncomputable def bGraphs(u:List V)(nd:u.Nodup):List (Graph V):=by
  classical exact (allGraphs u nd).filter (fun G=>decide (ConnectedOn G u ∧ ¬HasBridge G))
theorem bGraphsIff{u:List V}(nd:u.Nodup)(G:Graph V):G∈bGraphs u nd ↔ Simple G ∧ Supported G u ∧ ConnectedOn G u ∧ ¬HasBridge G:=by
  classical simp [bGraphs,allGraphsIff,and_assoc]
theorem bND{u:List V}(nd:u.Nodup):(bGraphs u nd).Nodup:=(allGraphsSize nd).1.filter _
theorem bMove{u:List V}{v:List W}(e:Naming u v)(nu:u.Nodup)(nv:v.Nodup){G:Graph V}(h:G∈bGraphs u nu):e.moved G∈bGraphs v nv:=by
  obtain ⟨sg,sp,c,no⟩:=(bGraphsIff _ _).mp h
  exact (bGraphsIff _ _).mpr ⟨e.msimple sg,e.msupp _,e.mconn sg sp c,fun j=>no (e.bridgePull sg sp j)⟩
theorem bRelabel{u:List V}{v:List W}(e:Naming u v)(nu:u.Nodup)(nv:v.Nodup):(bGraphs u nu).length=(bGraphs v nv).length:=by
  classical
  have le{A B:Type}[DecidableEq A][DecidableEq B]{s:List A}{t:List B}(f:Naming s t)(a:s.Nodup)(b:t.Nodup):(bGraphs s a).length≤(bGraphs t b).length:=by
    have sub:(bGraphs s a).map f.moved ⊆ bGraphs t b:=by intro x m;obtain ⟨G,mg,rfl⟩:=List.mem_map.mp m;exact bMove f a b mg
    have nd:((bGraphs s a).map f.moved).Nodup:=by
      apply List.pairwise_map.mpr;apply (bND a).imp_of_mem;intro G D mg md ne eq;apply ne
      have q:=congrArg f.inv.moved eq
      rwa [f.roundtrip ((bGraphsIff a G).mp mg).2.1,f.roundtrip ((bGraphsIff a D).mp md).2.1] at q
    simpa only [List.length_map] using size_le nd sub
  exact Nat.le_antisymm (le e nu nv) (le e.inv nv nu)
omit [DecidableEq V] in
noncomputable def indexNaming{u:List V}(nu:u.Nodup){n:Nat}(len:u.length=n)(pos:0<n):Naming u (finiteHost n).all:=by
  classical
  let back:=entry u (Nat.le_of_eq len.symm)
  have onto(x:V)(m:x∈u):∃i:Fin n,back i=x:=by obtain ⟨j,b,e⟩:=List.getElem_of_mem m;exact ⟨⟨j,by omega⟩,e⟩
  let forw(x:V):Fin n:=if m:x∈u then Classical.choose (onto x m) else ⟨0,pos⟩
  have left(x:V)(m:x∈u):back (forw x)=x:=by simp only [forw,dif_pos m];exact Classical.choose_spec (onto x m)
  have ins(i:Fin n):back i∈u:=List.getElem_mem ..
  exact ⟨forw,back,fun x _=>(finiteHost n).full (forw x),fun i _=>ins i,left,fun i _=>entryInj nu (Nat.le_of_eq len.symm) _ _ (left _ (ins i))⟩
noncomputable def ordinaryB(j:Nat):Nat:=(bGraphs (finiteHost j).all (finiteHost j).nd).length
theorem bridgelessBySize{u:List V}(nd:u.Nodup){j:Nat}(le:u.length=j)(pos:0<j):(bGraphs u nd).length=ordinaryB j:=bRelabel (indexNaming nd le pos) nd _
#print axioms bRelabel
#print axioms bridgelessBySize
end A5.Components
