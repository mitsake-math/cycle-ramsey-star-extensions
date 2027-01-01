import A5FiberSum
namespace A5
namespace Fib
variable {V:Type} [DecidableEq V]
def profile (s:V→Nat) (L:List V) := (L.filter (fun i=>decide (2≤s i))).map (fun i=>s i-2)

omit [DecidableEq V] in
theorem sumHead (i:V) (L:List V) (g:V→Nat):sumOn (i::L) g=g i+sumOn L g:=rfl
omit [DecidableEq V] in
theorem profileSums (s:V→Nat) (L:List V) (pos:∀i,i∈L → 0<s i) :
    let w:=profile s L
    sumOn L s=L.length+w.sum+w.length ∧
    sumOn L (fun i=>pairsN (s i))=(w.map (fun z=>pairsN (z+2))).sum ∧
    sumOn L (fun i=>if 2≤s i then s i else 0)=w.sum+2*w.length :=by
  induction L with
  | nil=>simp [profile,sumOn]
  | cons i L ih=>
    have ⟨a,b,c⟩:=ih (fun x m=>pos x (by simp [m]))
    have hi:=pos i (by simp)
    by_cases big:2≤s i
    · have e:s i-2+2=s i:=by omega
      simp only [profile] at a b c
      simp only [sumHead,profile,List.filter_cons,decide_eq_true_eq,big,if_true,List.map_cons,List.length_cons,List.sum_cons,e]
      exact ⟨by omega,by rw [b],by omega⟩
    · have e:s i=1:=by omega
      simp only [profile] at a b c
      simp only [sumHead,profile,List.filter_cons,decide_eq_true_eq,big,if_false,List.length_cons,e,show pairsN 1=0 by decide,show ¬2≤1 by decide,Nat.zero_add]
      exact ⟨by omega,b,c⟩

theorem sizableVertices (f:V→V) (U:List V) :
    let s:=fun i=>(fiber f U i).length
    (U.filter (fun i=>decide (2≤s (f i)))).length=
      sumOn (labels f U) (fun i=>if 2≤s i then s i else 0) :=by
  intro s
  let g (i:V):=if 2≤s (f i) then 1 else 0
  have count (l:List V):sumOn l g=(l.filter (fun i=>decide (2≤s (f i)))).length:=by
    induction l with
    | nil=>rfl
    | cons i l ih=>
      change g i+sumOn l g=_
      by_cases h:2≤s (f i) <;> simp [g,h,ih,List.filter_cons,Nat.add_comm]
  have localVal (i:V):sumOn (fiber f U i) g=(if 2≤s i then s i else 0):=by
    by_cases h:2≤s i
    · rw [if_pos h];change _=(fiber f U i).length;rw [←sumOnes (fiber f U i)];apply sumCong;intro x m
      simp [g,(fiberMem.mp m).2,h]
    · rw [if_neg h,←sumZero (fiber f U i)];apply sumCong;intro x m
      simp [g,(fiberMem.mp m).2,h]
  rw [←count];rw [←sumFibers U (labels f U) (labelsNodup ..) f (fun i m=>(labelsMem ..).mpr ⟨i,m,rfl⟩)]
  exact sumCong _ (fun i _=>localVal i)

omit [DecidableEq V] in
theorem dropMatchingIndices {F:Graph V} {p:Nat} (M:MatchingSlots F p) (a b:V) :
    ∃I:List (Fin p),I.Nodup ∧ p≤I.length+1 ∧ ∀i,i∈I → ¬Pair a b (M.left i) (M.right i) :=by
  let S:=List.finRange p
  have ns:S.Nodup:=(finiteHost p).nd
  by_cases ex:∃j,Pair a b (M.left j) (M.right j)
  · obtain ⟨j,jp⟩:=ex
    have mj:j∈S:=(finiteHost p).full j
    refine ⟨S.erase j,ns.erase j,by rw [List.length_erase_of_mem mj];simp [S];omega,?_⟩
    intro i mi ip;have ne: i≠j:=(ns.mem_erase_iff.mp mi).1
    rcases ip with ⟨x,y⟩|⟨x,y⟩ <;> rcases jp with ⟨z,t⟩|⟨z,t⟩
    · exact ne (M.linj _ _ (x.trans z.symm))
    · exact M.dis i j (x.trans t.symm)
    · exact M.dis i j (x.trans t.symm)
    · exact ne (M.linj _ _ (x.trans z.symm))
  · exact ⟨S,ns,by simp [S],fun i _ h=>ex ⟨i,h⟩⟩

theorem survivingMatchingVertices {F:Graph V} (H:Host V) {p:Nat} (M:MatchingSlots F p) (I:List (Fin p))
    (ni:I.Nodup) (surv:p≤I.length+1) (f:V→V) (same:∀i,i∈I → f (M.left i)=f (M.right i)) :
    2*p≤(H.all.filter (fun t=>decide (2≤(fiber f H.all (f t)).length))).length+2 :=by
  let T:=H.all.filter (fun t=>decide (2≤(fiber f H.all (f t)).length))
  have large {a b:V} (ab:a≠b) (eq:f a=f b) : a∈T:=by
    apply List.mem_filter.mpr;refine ⟨H.full _,decide_eq_true ?_⟩
    exact size_le (u:=[a,b]) (by simp [ab]) (by
      intro x m;rcases List.mem_cons.mp m with rfl|m;exact fiberMem.mpr ⟨H.full _,rfl⟩
      simp at m;subst x;exact fiberMem.mpr ⟨H.full _,eq.symm⟩)
  have nd:((I.map M.left)++(I.map M.right)).Nodup:=List.pairwise_append.mpr
    ⟨mapDistinct M.linj ni,mapDistinct M.rinj ni,by intro x mx y my;obtain ⟨i,_,rfl⟩:=List.mem_map.mp mx;obtain ⟨j,_,rfl⟩:=List.mem_map.mp my;exact M.dis _ _⟩
  have sz:=size_le nd (w:=T) (by
    intro x m;rcases List.mem_append.mp m with m|m
    · obtain ⟨i,mi,rfl⟩:=List.mem_map.mp m;exact large (M.dis i i) (same i mi)
    · obtain ⟨i,mi,rfl⟩:=List.mem_map.mp m;exact large (Ne.symm (M.dis i i)) (same i mi).symm)
  simp only [List.length_append,List.length_map] at sz
  change 2*p≤T.length+2;omega
#print axioms survivingMatchingVertices
end Fib
end A5



