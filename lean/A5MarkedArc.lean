import A5MarkedGaps
namespace A5
variable {V : Type} [DecidableEq V]

theorem markedArcBound {G : Graph V} {L t : Nat} (c : Cycle G L) (p : V→Bool) {a : V} (ma : a∈c.s)
    (lt : t≤L) (ind : ∀i,i∈c.s → p i=true → p (c.next i)=false)
    (gap : ∀j,1≤j → j≤t → p (iterateStep c.next a j)=false) :
    2*(c.s.filter p).length≤L-t+1 := by
  let f:=iterateStep c.next a
  let hit (i : Nat):=p (f i)
  let ix:=List.range' 1 L
  obtain ⟨_,nn,_⟩:=cycleTrace c ma
  have nc (i j : Nat) (mi:i∈ix) (mj:j∈ix) (eq:f i=f j) : i=j := by
    have hi:=List.mem_range'_1.mp mi;have hj:=List.mem_range'_1.mp mj
    have nexti : c.next (f (i-1))=f i := by change f (i-1+1)=_;rw [show i-1+1=i by omega]
    have nextj : c.next (f (j-1))=f j := by change f (j-1+1)=_;rw [show j-1+1=j by omega]
    have same := (c.inv _ (traceInside c ma (i-1))).symm.trans ((congrArg c.prev (nexti.trans (eq.trans nextj.symm))).trans (c.inv _ (traceInside c ma (j-1))))
    have z:=injectionRange nn (i:=i-1) (j:=j-1) (by omega) (by omega) same;omega
  have nd : (ix.map f).Nodup := List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun mi mj ne e => ne (nc _ _ mi mj e)) (List.nodup_range' ..))
  have per : (ix.map f).Perm c.s := permSameLength nd (by intro b m;obtain ⟨i,_,rfl⟩:=List.mem_map.mp m;exact traceInside c ma i) (by simp [ix,c.len])
  have eq : (c.s.filter p).length=(ix.filter hit).length := by
    have z:=(per.filter p).length_eq;simpa only [List.filter_map,List.length_map] using z.symm
  have sp : ix=List.range' 1 t++List.range' (1+t) (L-t) := by rw [List.range'_append_1,show t+(L-t)=L by omega]
  have empty : (List.range' 1 t).filter hit=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i m
    have b:=List.mem_range'_1.mp m;have g:=gap i (by omega) (by omega)
    change ¬p (f i)=true;rw [g];decide
  have out:=lineIndependent hit (fun i => ind _ (traceInside c ma i)) (1+t) (L-t)
  rwa [eq,sp,List.filter_append,empty,List.nil_append]
#print axioms markedArcBound
end A5
