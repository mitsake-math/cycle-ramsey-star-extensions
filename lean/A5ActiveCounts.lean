import A5SupportPartition
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
def ordinaryQ(n:Nat):Nat:=2^(pairsN n)-((List.range n).attach.map (fun i=>binom n i.val * ordinaryQ i.val)).sum
termination_by n
decreasing_by exact List.mem_range.mp i.property
theorem qStep(n:Nat):ordinaryQ n=2^(pairsN n)-((List.range n).map (fun i=>binom n i*ordinaryQ i)).sum:=by rw [ordinaryQ];simp
private theorem lenFlat {A B:Type}(l:List A)(f:A→List B):(l.flatMap f).length=(l.map (fun x=>(f x).length)).sum:=by
  induction l with|nil=>rfl|cons a l ih=>simp [ih]
private theorem appendS (x y:List Nat):(x++y).sum=x.sum+y.sum:=by induction x with|nil=>simp|cons a l ih=>simp [ih,Nat.add_assoc]
theorem supportGroup {u:List V}(nd:u.Nodup):2^(pairsN u.length)=
    ((List.range (u.length+1)).map (fun i=>((subs u i).map (fun X=>(activeGraphs X).length)).sum)).sum:=by
  have per:=(supportPerm nd).length_eq.trans (allGraphsSize nd).2
  rw [←per,supportPieces,lenFlat];simp only [supportLayer,lenFlat]
omit [DecidableEq V] in
theorem allSubset(u:List V):subs u u.length=[u]:=by
  induction u with
  | nil=>rfl
  | cons x l ih=>
    have z:subs l (l.length+1)=[]:=by
      apply List.eq_nil_iff_forall_not_mem.mpr;intro y my;have h:=subsSound my;have q:=h.1.length_le;omega
    simp [subs,z,ih]
theorem ordinaryActiveCount(n:Nat):∀u:List V,u.length=n→u.Nodup→(activeGraphs u).length=ordinaryQ n:=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro u le nd
    have grp:=supportGroup nd
    have top:subs u n=[u]:=by simpa only [le] using allSubset u
    rw [le,List.range_succ,List.map_append,appendS] at grp
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,top] at grp
    have calcRows(i:Nat)(mi:i∈List.range n):
        ((subs u i).map (fun X=>(activeGraphs X).length)).sum=binom n i*ordinaryQ i:=by
      have eq:((subs u i).map (fun X=>(activeGraphs X).length))=(subs u i).map (fun _=>ordinaryQ i):=by
        apply List.map_inj_left.mpr;intro X mx;exact ih i (List.mem_range.mp mi) X (subsSound mx).2 ((subsSound mx).1.nodup nd)
      rw [eq,cartConst,subsCount,le]
    have eq:=List.map_inj_left.mpr calcRows
    rw [eq] at grp;rw [qStep];omega
theorem layerCount{u:List V}(nd:u.Nodup)(i:Nat):(supportLayer u i).length=binom u.length i * ordinaryQ i:=by
  rw [supportLayer,lenFlat]
  have eq:((subs u i).map (fun X=>(activeGraphs X).length))=(subs u i).map (fun _=>ordinaryQ i):=by
    apply List.map_inj_left.mpr;intro X mx;exact ordinaryActiveCount _ X (subsSound mx).2 ((subsSound mx).1.nodup nd)
  rw [eq,cartConst,subsCount]
noncomputable def atMostSupport(u:List V)(m:Nat):List (Graph V):=(List.range (m+1)).flatMap (supportLayer u)
theorem supportLimitIff {u:List V}(nd:u.Nodup)(m:Nat)(G:Graph V):
    G∈atMostSupport u m ↔ G∈allGraphs u nd ∧ (supportKey u G).length≤m:=by
  constructor
  · intro h;obtain ⟨i,mi,g⟩:=List.mem_flatMap.mp h
    have n:=layerKeySize nd g;have ii:=List.mem_range.mp mi
    obtain ⟨X,mx,_⟩:=List.mem_flatMap.mp g
    have sub:=(subsSound mx).1.length_le;have lx:=(subsSound mx).2
    exact ⟨(piecesIff nd G).mp (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),g⟩),by omega⟩
  · rintro ⟨h,ht⟩;obtain ⟨i,_,g⟩:=List.mem_flatMap.mp ((piecesIff nd G).mpr h)
    have n:=layerKeySize nd g;exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),g⟩
theorem supportLimitCount {u:List V}(nd:u.Nodup)(m:Nat):(atMostSupport u m).Nodup ∧
    (atMostSupport u m).length=((List.range (m+1)).map (fun i=>binom u.length i*ordinaryQ i)).sum:=by
  constructor
  · refine List.pairwise_flatMap.mpr ⟨fun i _=>layerND nd i,?_⟩
    exact List.nodup_range.imp (fun ne x mx y my eq=>by subst y;exact ne ((layerKeySize nd mx).symm.trans (layerKeySize nd my)))
  · rw [atMostSupport,lenFlat];simp only [layerCount nd]
#print axioms qStep
#print axioms ordinaryActiveCount
#print axioms layerCount
#print axioms supportLimitIff
#print axioms supportLimitCount
end A5.Components
