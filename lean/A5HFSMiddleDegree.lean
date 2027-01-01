import A5HFSTrackStitch
namespace A5.HFS
variable {V:Type} [DecidableEq V]
theorem middleDegree {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(odd:n%2=1)
    (f:RimFrame G U n)(ban:¬Nonempty (Cycle G (n-1))){t:V}(mt:t∈f.c.s)
    (word:∀i,i<n-2 → (G f.a (iterateStep f.c.next t i) ↔ 2≤i ∧ i%2=0) ∧
                       (G f.b (iterateStep f.c.next t i) ↔ 3≤i ∧ i%2=1)):
    2*degOn G (iterateStep f.c.next t (n-2-2)) U≤n-1:=by
  classical
  let c:=f.c;let L:=n-2;let v:=iterateStep c.next t;let z:=v (L-2)
  obtain ⟨ret,nd,all⟩:=cycleTrace c mt
  have m(i:Nat):v i∈c.s:=traceInside c mt i
  have no:¬Nonempty (Cycle G (L+1)):=by rwa [show L+1=n-1 by dsimp only [L] <;> omega]
  have marked(i:Nat)(b:i<L)(lo:2≤i)(par:i%2=0):G f.a (v i):=(word i b).1.mpr ⟨lo,par⟩
  have predA:G f.a (v (L-3)):=marked _ (by dsimp only [L] <;> omega) (by dsimp only [L] <;> omega) (by dsimp only [L] <;> omega)
  have succA:G f.a (v (L-1)):=marked _ (by dsimp only [L] <;> omega) (by dsimp only [L] <;> omega) (by dsimp only [L] <;> omega)
  have s3:c.next (v (L-3))=z:=by change v (L-3+1)=v (L-2);congr 1;dsimp [L];omega
  have s1:c.next (v (L-1))=v 0:=by change v (L-1+1)=v 0;rw [show L-1+1=L by dsimp only [L] <;> omega];exact ret
  have sz:c.next z=v (L-1):=by change v (L-2+1)=v (L-1);congr 1;dsimp [L];omega
  have neq{j:Nat}(ej:G z (v j)):z≠v j:=fun h=>sg.1 _ (h ▸ ej)
  have after(p:V)(mp:p∈c.s)(ap:G f.a p)(ed:G z (c.next p)):False:=by
    have xy:v (L-3)≠p:=fun h=>sg.1 _ ((s3.symm.trans (congrArg c.next h)) ▸ ed)
    exact (successorsApart sg c (by omega) no f.oa (m _) mp xy predA ap) (s3.symm ▸ ed)
  have allA(q:V)(mq:q∈c.s)(edge:G z q):G f.a q:=by
    obtain ⟨j,mj,eq⟩:=List.mem_map.mp ((all q).mp mq)
    have jj:j<L:=List.mem_range.mp mj
    change v j=q at eq;subst q
    by_cases e:j=0
    · subst j;exact False.elim (after _ (m _) succA (s1.symm ▸ edge))
    by_cases e1:j=1
    · subst j
      let d:=reverseCycle sg c
      have dnext(y:V):d.next y=c.prev y:=rfl
      have pz:d.next (v (L-1))=z:=by rw [dnext,←sz];exact c.inv _ (m _)
      have pone:d.next (v 2)=v 1:=c.inv _ (m 1)
      have diff:v (L-1)≠v 2:=fun h=>neq edge (pz.symm.trans ((congrArg d.next h).trans pone))
      have neg:=successorsApart sg d (by omega) no f.oa (m (L-1)) (m 2) diff succA (marked 2 (by dsimp only [L] <;> omega) (by decide) (by decide))
      exact False.elim (neg (by rw [pz,pone];exact edge))
    by_cases ev:j%2=0
    · exact marked j jj (by omega) ev
    · have ap:=marked (j-1) (by omega) (by omega) (by omega)
      have sn:c.next (v (j-1))=v j:=by change v (j-1+1)=v j;congr 1;omega
      exact False.elim (after _ (m _) ap (sn.symm ▸ edge))
  have mono(l:List V)(inc:l⊆c.s):degOn G z l≤degOn G f.a l:=by
    induction l with
    | nil=>simp
    | cons x l ih=>
      have sub:=ih (fun _ h=>inc (List.mem_cons_of_mem _ h))
      have imp:=allA x (inc (List.mem_cons_self ..))
      rw [degCons,degCons]
      by_cases p:G z x <;> by_cases q:G f.a x <;> simp_all [flagEdge] <;> omega
  have rim:=mono c.s (fun _ h=>h)
  have na:¬G f.a z:=by
    intro h;have h':= (word (L-2) (by dsimp only [L] <;> omega)).1.mp h;dsimp [L] at h';omega
  have bz:G f.b z:=(word (L-2) (by dsimp only [L] <;> omega)).2.mpr (by dsimp only [L] <;> omega)
  have za:¬G z f.a:=fun h=>na (sg.2 _ _ h)
  have zb:=sg.2 _ _ bz
  have deg:=degPerm G z f.part;simp only [degCons] at deg;simp [flagEdge,za,zb] at deg
  have bound:=holeIdentity sg c (by omega) no f.oa
  have eq:1+degOn G z c.s=degOn G z U:=by simpa [c] using deg
  change 2*degOn G z U≤n-1;omega
#print axioms middleDegree
end A5.HFS
