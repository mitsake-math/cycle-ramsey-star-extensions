import A5QuadrilateralDensity
namespace A5.Quad
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
theorem highDegree (H:Host V){G:Graph V}(sg:Simple G)(no:¬Nonempty (Cycle G 4))
    (big:8≤H.all.length)(ex:∃a b,G a b)
    (sat:∀a b,G a b → H.all.length≤degOn G a H.all+degOn G b H.all+1):
    ∃v, H.all.length≤degOn G v H.all+2 :=by
  classical
  obtain ⟨v,hi⟩:=maxNeighbours H sg no big ex sat
  let Y:=neigh H (ComplementGraph G) v
  have de:=complementaryDegrees G sg v H.all H.nd
  have ey : degOn G v H.all+Y.length+1=H.all.length :=by simpa [Y,lenNeigh,H.full] using de
  have ly:Y.length≤2:=by omega
  have side (z:V) (nz:z≠v) (out:¬G v z):z∈Y:=memNeigh.mpr ⟨Ne.symm nz,out⟩
  have anch (x:V) (ne:x≠v) : ∃w,∀z,G x z → G v z → z=w:=by
    obtain ⟨w,h⟩:=pick (P:=fun z=>G x z ∧ G v z) v (fun a b ha hb ne'=>ne' (uniqueCommon sg no ne ha.1 ha.2 hb.1 hb.2))
    exact ⟨w,fun _ g t=>h _ ⟨g,t⟩⟩
  have in4 (x:V) (e:G v x):degOn G x H.all≤4:=by
    obtain ⟨w,u⟩:=anch x (fun h=>sg.1 v (h ▸ e))
    have sub:neigh H G x⊆v::w::Y:=by
      intro z m;by_cases eq:z=v
      · simp [eq]
      by_cases q:G v z
      · simp [u z (memNeigh.mp m) q]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (side z eq q))
    have p:=size_le (ndNeigh H G x) sub;rw [lenNeigh] at p
    simp only [List.length_cons] at p;omega
  have out2 (z:V) (mz:z∈Y):degOn G z H.all≤2:=by
    have nz:ComplementGraph G v z:=memNeigh.mp mz
    obtain ⟨w,u⟩:=anch z (Ne.symm nz.1)
    have sub:neigh H G z⊆w::Y.erase z:=by
      intro x m
      have gx:=memNeigh.mp m
      by_cases e:G v x
      · simp [u x gx e]
      apply List.mem_cons_of_mem;apply ((ndNeigh H _ _).mem_erase_iff).mpr
      refine ⟨fun h=>sg.1 z (h ▸ gx),side _ ?_ e⟩
      intro h;subst x;exact nz.2 (sg.2 _ _ gx)
    have p:=size_le (ndNeigh H G z) sub;rw [lenNeigh] at p
    simp only [List.length_cons,List.length_erase_of_mem mz] at p;omega
  have noXY (x z:V)(vx:G v x)(mz:z∈Y):¬G x z:=by
    intro xz;have h:=sat x z xz;have a:=in4 x vx;have b:=out2 z mz;omega
  have in2 (x:V)(vx:G v x):degOn G x H.all≤2:=by
    obtain ⟨w,u⟩:=anch x (fun h=>sg.1 v (h ▸ vx))
    have sub:neigh H G x ⊆ [v,w]:=by
      intro z m;by_cases eq:z=v
      · simp [eq]
      have xz:=memNeigh.mp m
      by_cases q:G v z
      · simp [u z xz q]
      exact False.elim (noXY x z vx (side z eq q) xz)
    exact size_le (ndNeigh H G x) sub
  have in1 (x:V)(vx:G v x):degOn G x H.all≤1:=by
    have sub:neigh H G x⊆[v]:=by
      intro z m;by_cases eq:z=v
      · simp [eq]
      have xz:=memNeigh.mp m
      by_cases q:G v z
      · have p:=sat x z xz;have a:=in2 x vx;have b:=in2 z q;omega
      exact False.elim (noXY x z vx (side z eq q) xz)
    exact size_le (ndNeigh H G x) sub
  obtain ⟨x,m,_⟩:=fresh (bans:=[]) (ndNeigh H G v) (by simp [lenNeigh];omega)
  have q:=memNeigh.mp m;have p:=sat v x q;have i:=in1 x q
  exact ⟨v,by omega⟩

theorem lowCliqueVertex (H:Host V){G:Graph V}(sg:Simple G)(big:8≤H.all.length)
    (nr:¬Nonempty (Cycle G H.all.length))(nb:¬Nonempty (Cycle (ComplementGraph G) 4)):
    ∃v,degOn G v H.all≤1:=by
  classical
  have no:NoLarge G H.all H.all.length:=by
    rintro L hl ⟨c⟩
    have u:=size_le c.nd (w:=H.all) (fun t _=>H.full t);rw [c.len] at u
    have eq:L=H.all.length:=by omega
    subst L;exact nr (weakenCycle c (fun _ _ e=>e.2.2))
  obtain ⟨D,sd,sub,ban,sat⟩:=maximalLowDegree H sg (by omega) no
  have nd:¬Nonempty (Cycle (ComplementGraph D) 4):=by
    rintro ⟨c⟩;exact nb (weakenCycle c (fun i j e=>⟨e.1,fun g=>e.2 (sub i j g)⟩))
  have es:∃a b,ComplementGraph D a b:=by
    apply Classical.byContradiction;intro empty
    have cl:IsCliqueOn D H.all:=by
      intro i j _ _ ne;exact Classical.byContradiction (fun mis=>empty ⟨i,j,ne,mis⟩)
    obtain ⟨c⟩:=cliqueCycle H.nd cl (by omega : 3≤H.all.length) (Nat.le_refl _)
    exact ban _ (Nat.le_refl _) (fullSupport H c)
  let G':=ComplementGraph D
  have mx (a b:V)(e:G' a b): H.all.length≤degOn G' a H.all+degOn G' b H.all+1:=by
    have a1:=complementaryDegrees D sd a H.all H.nd;have b1:=complementaryDegrees D sd b H.all H.nd
    simp only [if_pos (H.full _)] at a1 b1
    have z:=sat a b e.1 e.2;dsimp [G'];omega
  obtain ⟨v,deg⟩:=highDegree H (simpleComplement sd) nd big es mx
  have p:=complementaryDegrees D sd v H.all H.nd;simp only [if_pos (H.full _)] at p
  have le:=degreeMono sub v H.all
  exact ⟨v,by omega⟩
#print axioms highDegree
#print axioms lowCliqueVertex
end A5.Quad
