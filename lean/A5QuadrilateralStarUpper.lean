import A5QuadrilateralFeasibility
import A5QuadrilateralOreStar
namespace A5.Quad
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
theorem highStarUpper (H:Host V){F:Graph V}{n d:Nat}(hn:7≤n)(order:H.all.length=n)(atn:Attains F n 4 d):
    d≤4:=by
  classical
  obtain ⟨R,B,r,b,sr,sb,cover,wild,nd,len,nr,nb⟩:=atn
  have sr0:¬Nonempty (Cycle R n):=fun ⟨c⟩=>nr (mapSimpleCycle some (fun _ _ e=>Option.some.inj e) (fun _ _ e=>e) (by omega) c)
  have sb0:¬Nonempty (Cycle B 4):=fun ⟨c⟩=>nb (mapSimpleCycle some (fun _ _ e=>Option.some.inj e) (fun _ _ e=>e) (by decide) c)
  obtain ⟨v,one⟩:=lowOfSafe H (by omega) order (show Safe F R B n 4 from ⟨sr,sb,cover,wild,sr0,sb0⟩)
  let W:=H.all.erase v
  have ww (x:V): x∈W ↔ x≠v:=by simp [W,H.nd.mem_erase_iff,H.full]
  have wlen:W.length=n-1:=by simp [W,List.length_erase_of_mem (H.full v),order]
  have nw:W.Nodup:=H.nd.erase _
  obtain ⟨w,wm,_⟩:=fresh (bans:=[]) nw (by simp [wlen];omega)
  obtain ⟨z,zv,runiq⟩:∃z,z≠v ∧ ∀t,R v t → t=z:=by
    by_cases has:∃t,R v t
    · obtain ⟨t,m⟩:=has;exact ⟨t,fun e=>sr.1 v (e ▸ m),fun a h=>one a t h m⟩
    exact ⟨w,(ww w).mp wm,fun t m=>False.elim (has ⟨t,m⟩)⟩
  have spoke (x:V)(xv:x≠v)(xz:x≠z):B v x:=(cover v x (Ne.symm xv)).resolve_left (fun e=>xz (runiq x e))
  have anch (x:V)(xv:x≠v):∃w,∀i,i∈W → B x i → i≠z → i=w:=by
    obtain ⟨w,q⟩:=pick (P:=fun i=>i∈W ∧ B x i ∧ i≠z) v (fun i j hi hj ne=>ne (uniqueCommon sb sb0 xv hi.2.1
      (spoke _ ((ww i).mp hi.1) hi.2.2) hj.2.1 (spoke _ ((ww j).mp hj.1) hj.2.2)))
    exact ⟨w,fun i m e nz=>q i ⟨m,e,nz⟩⟩
  have bound2 (x:V)(mx:x∈W):degOn B x W≤2:=by
    obtain ⟨w,q⟩:=anch x ((ww x).mp mx)
    have sub:W.filter (flagEdge B x)⊆[w,z]:=by
      intro i h;obtain ⟨mi,he⟩:=List.mem_filter.mp h
      by_cases iz:i=z
      · simp [iz]
      · simp [q _ mi ((flagEdge_iff ..).mp he) iz]
    exact size_le (nw.filter _) sub
  have bound1 (x:V)(mx:x∈W)(miss:¬B x z):degOn B x W≤1:=by
    obtain ⟨w,q⟩:=anch x ((ww x).mp mx)
    have sub:W.filter (flagEdge B x)⊆[w]:=by
      intro i h;obtain ⟨mi,he⟩:=List.mem_filter.mp h;have edge: B x i:=(flagEdge_iff ..).mp he
      exact List.mem_singleton.mpr (q _ mi edge (fun e=>miss (e ▸ edge)))
    exact size_le (nw.filter _) sub
  have ore (i j:V)(mi:i∈W)(mj:j∈W)(ij:i≠j)(_miss:¬R i j):
      W.length+1≤degOn R i W+degOn R j W:=by
    have degree (i:V)(m:i∈W):W.length≤degOn R i W+degOn B i W+1:=by
      have sum:=complementaryDegrees R sr i W nw;simp only [if_pos m] at sum
      have le:=degreeMono (G:=ComplementGraph R) (D:=B) (fun a b e=>(cover a b e.1).resolve_left e.2) i W;omega
    have di:=degree i mi;have dj:=degree j mj
    by_cases iz:B i z
    · have jz:¬B j z:=by
        intro e
        have inz:i≠z:=fun h=>sb.1 _ (h ▸ iz)
        have jnz:j≠z:=fun h=>sb.1 _ (h ▸ e)
        exact ij (uniqueCommon sb sb0 zv (sb.2 _ _ iz) (spoke _ ((ww i).mp mi) inz)
          (sb.2 _ _ e) (spoke _ ((ww j).mp mj) jnz))
      have u:=bound2 i mi;have t:=bound1 j mj jz;omega
    have u:=bound1 i mi iz;have t:=bound2 j mj;omega
  obtain ⟨a,ra⟩:=pick (P:=fun i=>i∈r ∧ i∈W) v (fun i j p q ne=>
    avoid nr p.1 q.1 (by have z:=oreForbidden sr nw (by omega) ore p.2 q.2 ne;rwa [show W.length+1=n by omega] at z))
  have buniq (i j:V)(p:i∈b ∧ i≠v ∧ i≠z)(q:j∈b ∧ j≠v ∧ j≠z)(ne:i≠j):False:=
    nb (closeStar (l:=[v]) (by simp [ne,p.2.1,q.2.1]) rfl p.1 q.1 ⟨sb.2 _ _ (spoke _ p.2.1 p.2.2),spoke _ q.2.1 q.2.2⟩)
  obtain ⟨c,bc⟩:=pick (P:=fun i=>i∈b ∧ i≠v ∧ i≠z) v (fun i j=>buniq i j)
  have sub:r++b ⊆ [v,z,a,c]:=by
    intro i m;by_cases iv:i=v
    · simp [iv]
    by_cases iz:i=z
    · simp [iz]
    rcases List.mem_append.mp m with ir|ib
    · simp [ra i ⟨ir,(ww i).mpr iv⟩]
    · simp [bc i ⟨ib,iv,iz⟩]
  have cap:=size_le nd sub;simp only [List.length_cons,List.length_nil,len] at cap;exact cap
#print axioms highStarUpper
end A5.Quad
