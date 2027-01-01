import A5RootedRecurrence
namespace A5.Components
open TCount ColourWords
variable {V:Type} [DecidableEq V]
noncomputable def raw (a:V)(u:List V)(w:Nat):Nat:=by
  classical exact if d:u.Nodup then connectedWeight a u d w else 0
theorem rawOk (a:V){u:List V}(nd:u.Nodup)(w:Nat):raw a u w=connectedWeight a u nd w:=by classical simp [raw,nd]
def free (n w:Nat):Nat:=(2+w)^pairsN n
private theorem appendS (x y:List Nat):(x++y).sum=x.sum+y.sum:=by induction x with|nil=>simp|cons a l ih=>simp [ih,Nat.add_assoc]
private theorem flatW {A B:Type}(L:List A)(f:A→List B)(v:B→Nat):
    ((L.flatMap f).map v).sum=(L.map (fun x=>((f x).map v).sum)).sum:=by
  induction L with|nil=>rfl|cons a l ih=>simp [appendS,ih]
theorem complementSize {a:V}{l X:List V}(nd:(a::l).Nodup){i:Nat}(h:X∈anchored a l i):
    (rest (a::l) X).length=l.length-i:=by
  have p:=cutLength (a::l) (fun x=>decide (x∈X))
  rw [anchoredCanonical nd h] at p;have e:(List.filter (fun x=> !decide (x∈X)) (a::l))=rest (a::l) X:=by simp [rest]
  rw [e,(anchoredSize h).1,List.length_cons] at p;omega
theorem grouped {a:V}{l:List V}(nd:(a::l).Nodup)(w:Nat):
    free (l.length+1) w=((List.range (l.length+1)).map (fun i=>((anchored a l i).map (fun X=>raw a X w*free (l.length-i) w)).sum)).sum:=by
  let f(X:List V):=raw a X w*free (rest (a::l) X).length w
  have h:=rootedRecurrence nd w
  have e:((keysOf a l).attach.map (fun X=>connectedWeight a X.val (insideND X nd) w * (2+w)^pairsN (rest (a::l) X.val).length))=(keysOf a l).map f:=by
    have eq:((keysOf a l).attach.map (fun X=>connectedWeight a X.val (insideND X nd) w * (2+w)^pairsN (rest (a::l) X.val).length))=(keysOf a l).attach.map (fun X=>f X.val):=by
      apply List.map_inj_left.mpr;intro X _;rw [show f X.val=raw a X.val w*free (rest (a::l) X.val).length w from rfl,rawOk a (insideND X nd)];rfl
    exact eq.trans (by simp)
  rw [e] at h;unfold keysOf at h;rw [flatW] at h
  refine h.trans (congrArg List.sum (List.map_inj_left.mpr ?_));intro i _;apply congrArg List.sum;apply List.map_inj_left.mpr
  intro X hx;unfold f;rw [complementSize nd hx]
omit [DecidableEq V] in
theorem wholeKey {a:V}(l:List V):(anchored a l l.length)=[a::l]:=by
  have all:subs l l.length=[l]:=by
    induction l with
    | nil=>rfl
    | cons x t ih=>
      have z:subs t (t.length+1)=[]:=by
        apply List.eq_nil_iff_forall_not_mem.mpr;intro y my;have hh:=subsSound my;have q:=hh.1.length_le;omega
      simp [subs,ih,z]
  simp [anchored,all]
/-- Weighted red-connected ternary templates, by the scalar unlabelled-size recurrence. -/
def scalar (w:Nat):(n:Nat)→Nat
  | 0=>0
  | j+1=>free (j+1) w - ((List.range j).attach.map (fun i=>binom j i.val * scalar w (i.val+1)*free (j-i.val) w)).sum
termination_by n=>n
decreasing_by have h:=List.mem_range.mp i.property;omega
private theorem sumConst {A:Type}(l:List A)(c:Nat):(l.map (fun _=>c)).sum=l.length*c:=by
  induction l with|nil=>simp|cons a l ih=>simp [ih,Nat.add_mul,Nat.add_comm]
theorem scalarCorrect (w:Nat)(j:Nat):∀(a:V)(l:List V),l.length=j→(∀(nd:(a::l).Nodup),connectedWeight a (a::l) nd w=scalar w (j+1)):=by
  induction j using Nat.strongRecOn with
  | ind j ih=>
    intro a l le nd;have h:=grouped nd w;rw [le,List.range_succ,List.map_append,appendS] at h
    have top:=wholeKey (a:=a) l;rw [le] at top;simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h;rw [top] at h
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.sub_self,free,pairsN,Nat.pow_zero,Nat.mul_one,rawOk _ nd] at h
    let f(i:Nat):=binom j i*scalar w (i+1)*free (j-i) w
    have lower(i:Nat)(mi:i∈List.range j):((anchored a l i).map (fun X=>raw a X w*free (j-i) w)).sum=f i:=by
      have hlt:=List.mem_range.mp mi
      have eq:((anchored a l i).map (fun X=>raw a X w*free (j-i) w))=(anchored a l i).map (fun _=>scalar w (i+1)*free (j-i) w):=by
        apply List.map_inj_left.mpr;intro X mx;obtain ⟨t,mt,rfl⟩:=List.mem_map.mp mx
        have n:(a::t).Nodup:=(anchoredSize (show a::t∈anchored a l i from List.mem_map.mpr ⟨t,mt,rfl⟩)).2.2.nodup nd
        rw [rawOk _ n,ih i hlt a t (subsSound mt).2 n]
      rw [eq,sumConst];simp [anchored,subsCount,le,f,Nat.mul_assoc]
    have s:((List.range j).map (fun i=>((anchored a l i).map (fun X=>raw a X w*free (j-i) w)).sum))=(List.range j).map f:=List.map_inj_left.mpr lower
    change free (j+1) w=((List.range j).map (fun i=>((anchored a l i).map (fun X=>raw a X w*free (j-i) w)).sum)).sum+connectedWeight a (a::l) nd w at h
    rw [s] at h
    rw [scalar];have q:((List.range j).attach.map (fun i=>f i.val))=(List.range j).map f:=by simp
    change connectedWeight a (a::l) nd w=free (j+1) w-((List.range j).attach.map (fun i=>f i.val)).sum
    rw [q];omega
#print axioms grouped
#print axioms scalarCorrect
end A5.Components
