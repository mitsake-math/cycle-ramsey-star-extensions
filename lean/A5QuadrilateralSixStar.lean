import A5AppFiveFourMax
import A5AppQuadStarCert
namespace A5.App
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem ban6 {k:Nat}(G:Graph V)(no:¬Nonempty (Cycle G 6))(u:Fin k→V)(inj:∀i j,u i=u j → i=j):
    ∀a b c d e f,[a,b,c,d,e,f].Nodup → G (u a) (u b) → G (u b) (u c) → G (u c) (u d) → G (u d) (u e) → G (u e) (u f) → G (u f) (u a) → False:=by
  intro a b c d e f nd ab bc cd de ef fa;classical
  exact no (closeChain (a:=u a) (l:=[u b,u c,u d,u e,u f]) (mapDistinct inj nd) rfl (by decide) ⟨ab,bc,cd,de,ef,fa⟩)
theorem quadSixStarUpper (H:Host V) {F:Graph V} (o:H.all.length=6) {d:Nat} (act:Attains F 6 4 d):d≤4:=by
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
    let G':FQuadStar.P:=fun i j=>adjoin R r (u i) (u j)
    let D':FQuadStar.P:=fun i j=>adjoin B b (u i) (u j)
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
    exact FQuadStar.impossible (R:=G') (B:=D') ⟨fun _ _=>gr.2 _ _,fun _ _=>db.2 _ _,cover,ban6 _ nr u inj,ban4 _ nb u inj⟩
  · omega
#print axioms quadSixStarUpper
end A5.App
