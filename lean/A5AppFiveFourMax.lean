import A5AppFiveFour
import A5AppFiveStarCert
namespace A5.App
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem adjoinSimple (G:Graph V) (l:List V) (s:Simple G):Simple (adjoin G l):=by
  constructor
  · intro x;cases x with|none=>exact id|some a=>exact s.1 _
  · intro x y h;cases x <;> cases y <;> first|exact h|exact s.2 _ _ h
theorem fiveFourUpper (H:Host V) {F:Graph V} (o:H.all.length=6) {d:Nat} (act:Attains F 5 4 d):d≤4:=by
  classical
  by_cases enough:d≥5
  · apply False.elim
    obtain ⟨R,B,r,b,sr,sb,co,_wi,nd,len,nr,nb⟩:=act
    let l:=r++b
    let all:=fill H l
    have lens:6≤all.length:=by change 6≤(fill H (r++b)).length;rw [fillLen H nd,o];decide
    let g:=entry all lens
    have gi:=entryInj (fillNodup H nd) lens
    have oldmem (i:Fin 6) (hi:i.val<5):g i∈l:=by
      have bound:i.val<l.length:=by change i.val<(r++b).length;omega
      change (l++H.all.filter (fun i=>decide (i∉l)))[i.val]'_∈l
      rw [List.getElem_append_left bound];exact List.getElem_mem ..
    let u (i:Fin 7):Option V:=if h:i.val<6 then some (g ⟨i.val,h⟩) else none
    have inj (i j:Fin 7) (e:u i=u j):i=j:=by
      by_cases h:i.val<6 <;> by_cases h':j.val<6
      · simp only [u,dif_pos h,dif_pos h',Option.some.injEq] at e
        exact Fin.ext (congrArg (Fin.val (n:=6)) (gi _ _ e))
      · simp [u,h,h'] at e
      · simp [u,h,h'] at e
      · exact Fin.ext (by have bi:=i.isLt;have bj:=j.isLt;omega)
    let G':FFiveStar.P:=fun i j=>adjoin R r (u i) (u j)
    let D':FFiveStar.P:=fun i j=>adjoin B b (u i) (u j)
    have cover (i j:Fin 7) (lt:i<j) (notMissing:¬(i=5 ∧ j=6)):G' i j ∨ D' i j:=by
      have hi:i.val<6:=by change i.val<j.val at lt;have h:=j.isLt;omega
      by_cases hj:j.val<6
      · have ne:g ⟨i.val,hi⟩≠g ⟨j.val,hj⟩:=by
          intro h;have eq:=congrArg Fin.val (gi _ _ h);change i.val=j.val at eq;exact (Nat.ne_of_lt lt) eq
        simpa [G',D',u,hi,hj,adjoin] using co _ _ ne
      · have j6:j=6:=Fin.ext (by have h:=j.isLt;change j.val=6;omega)
        have i5:i.val<5:=by
          by_cases h:i.val=5
          · exact (notMissing ⟨Fin.ext h,j6⟩).elim
          · omega
        have cl:=oldmem ⟨i.val,hi⟩ i5
        simpa [G',D',u,hi,hj,adjoin,l] using List.mem_append.mp cl
    have gr:=adjoinSimple R r sr;have db:=adjoinSimple B b sb
    exact FFiveStar.impossible (R:=G') (B:=D') ⟨fun _ _=>gr.2 _ _,fun _ _=>db.2 _ _,cover,ban5 _ nr u inj,ban4 _ nb u inj⟩
  · omega
theorem appendixFiveFour (H:Host V) {F:Graph V} (s:Simple F) (o:H.all.length=6):
    ((Feasible F 5 2 ↔ Single F) ∧ (Single F → Maximum F 5 4 4)) ∧ OrdinaryCritical 5 4 6:=by
  obtain ⟨feas,low⟩:=fiveFourFeasible H s o
  refine ⟨⟨feas,fun f=>⟨low f,fun _ h=>fiveFourUpper H o h⟩⟩,?_⟩
  let U:=finiteHost 6
  have eq:U.all.length=6:=List.length_finRange
  let empty:Graph (Fin 6):=fun _ _=>False
  have se:Simple empty:=⟨fun _=>id,fun _ _ e=>e.elim⟩
  have st:Single empty:=⟨0,1,fun _ _ e=>e.elim⟩
  apply ordinaryCriticalOfStar (by decide) (by decide) (by decide : 4<6)
  exact ⟨(fiveFourFeasible U se eq).2 st, fun _ h=>fiveFourUpper U eq h⟩
#print axioms fiveFourUpper
#print axioms appendixFiveFour
end A5.App

