import A5BridgeBranchScalar
namespace A5.BridgeTree
open Components TCount
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
def Robust (K:List V)(G:Graph V):Prop:=Simple G ∧ Supported G K ∧ ConnectedOn G K ∧ ¬HasBridge G
theorem countedRobust{K:List V}(nd:K.Nodup)(pos:0<K.length):Counted (Robust K) (ordinaryB K.length):=
  ⟨bGraphs K nd,bND nd,bridgelessBySize nd rfl pos,bGraphsIff nd⟩
theorem blockCell {r:V}{l:List V}(nd:(r::l).Nodup)(X:Key r l):
    Counted (fun G:Graph V=>Conn (r::l) G ∧ block G r (r::l)=X.val)
       (ordinaryB X.val.length*branchesP X.val.length (rest (r::l) X.val).length):=by
  let Y:=rest (r::l) X.val
  have sep(x:V)(m:x∈Y):x∉X.val:=(restIff.mp m).2
  have pos:=List.length_pos_of_mem (anchoredSize (valid X)).2.1
  have base:=countedProd (countedRobust (insideND X nd) pos) (markedCount X.val (insideND X nd) Y (outsideND X nd))
  apply countedMap base (fun p=>assemble p.1 p.2)
  · rintro ⟨L,R⟩ ⟨⟨sl,su,c,n⟩,mm⟩;obtain ⟨s,sp,d⟩:=assembledSound (incl X) sl su ⟨c,n⟩ mm
    obtain ⟨conn,key⟩:=(assemblyFiber s sp nd X).mp d;exact ⟨⟨s,sp,conn⟩,key⟩
  · rintro ⟨C,R⟩ ⟨D,Q⟩ ⟨c,p⟩ ⟨d,q⟩ eq
    have x:=assemblyProjections sep c.2.1 p;have y:=assemblyProjections sep d.2.1 q
    exact Prod.ext (x.1.symm.trans ((congrArg (fun G=>OnSet G X.val) eq).trans y.1)) (x.2.symm.trans ((congrArg (fun G=>extract G X.val Y) eq).trans y.2))
  · rintro G ⟨⟨sg,su,co⟩,eq⟩
    have d:=(assemblyFiber sg su nd X).mpr ⟨co,eq⟩
    exact ⟨(OnSet G X.val,extract G X.val Y),⟨⟨simpleOnSet sg _,fun _ _ e=>⟨e.1,e.2.1⟩,d.robust⟩,markOf sg d.branch⟩,reassemble sg su⟩
theorem connectedByRootBlock{r:V}{l:List V}(nd:(r::l).Nodup):
    ordinaryC (l.length+1)=((List.range (l.length+1)).map (fun i=>binom l.length i*(ordinaryB (i+1)*branchesP (i+1) (l.length-i)))).sum:=by
  let f(a t:Nat):=ordinaryB a*branchesP a t
  have full:=countedPartition (keysOf r l) (keysND nd) (Conn (r::l)) (fun G=>block G r (r::l))
    (fun X=>f X.length (rest (r::l) X).length) (fun G _=>blockAnchored G r l) (fun X h=>blockCell nd ⟨X,h⟩)
  have all:=countedConn (r::l) nd (by simp)
  exact (countedUnique all full).trans (bins nd f)
/-- Paper §5.1: the scalar bridge-tree recurrence for actual labelled simple
connected bridgeless graphs (all orders, not merely a finite table). -/
theorem bridgeTreeRecurrence (j:Nat):
    ordinaryB (j+1)=ordinaryC (j+1)-
      ((List.range j).map (fun i=>binom j i*(ordinaryB (i+1)*branchesP (i+1) (j-i)))).sum:=by
  let L:=List.range (j+1)
  have len:L.length=j+1:=List.length_range
  obtain ⟨r,l,e⟩:∃r l,L=r::l:=by cases h:L with|nil=>rw [h] at len;simp at len|cons r l=>exact ⟨r,l,rfl⟩
  have nd:(r::l).Nodup:=e ▸ List.nodup_range
  rw [e,List.length_cons] at len
  have ll:l.length=j:=by omega
  have h:=connectedByRootBlock nd;rw [ll,List.range_succ,List.map_append] at h
  have plus(x y:List Nat):(x++y).sum=x.sum+y.sum:=by induction x with|nil=>simp|cons a t ih=>simp [ih,Nat.add_assoc]
  have diag:binom j j=1:=by
    have s:=binomSym j 0;simp only [Nat.add_zero,Nat.zero_add] at s;exact s.trans (by cases j <;> rfl)
  have p0:branchesP (j+1) 0=1:=by rw [branchesP]
  simp only [plus,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.sub_self,p0,diag,Nat.one_mul,Nat.mul_one] at h
  omega
#print axioms blockCell
#print axioms connectedByRootBlock
#print axioms bridgeTreeRecurrence
end A5.BridgeTree
