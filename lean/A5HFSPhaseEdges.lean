import A5HFSPhaseTools
namespace A5.HFS
variable {V:Type} [DecidableEq V]
theorem forwardObstruction {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)
    (f:RimFrame G U n)(p:Phase f)(ban:¬Nonempty (Cycle G (n-1)))(full:∀z,z∈f.c.s → p.side z=false → G f.a z)
    {t y:V}(mt:t∈f.c.s)(my:y∈f.c.s)(xp:p.side (f.c.next t)=false)(yp:p.side y=false)
    (edge:G (f.c.next t) y):¬G f.b t:=by
  intro bt;let c:=f.c;let L:=n-2;let v:=iterateStep c.next t
  obtain ⟨_,_,all⟩:=cycleTrace c mt
  obtain ⟨j,mj,eq⟩:=List.mem_map.mp ((all y).mp my)
  change v j=y at eq;have lt:j<L:=List.mem_range.mp mj
  have m(i:Nat):v i∈c.s:=traceInside c mt i
  have s0:=p.flip t mt;have s1:=p.flip (v 1) (m 1)
  have neg:¬G (v 1) (v 1):=sg.1 _
  have j0:j≠0:=by intro e;subst j;change t=y at eq;rw [←eq] at yp;simp_all
  have j1:j≠1:=by intro e;subst j;exact neg (by change G (f.c.next t) (v 1);rw [eq];exact edge)
  have j2:j≠2:=by intro e;subst j;rw [←eq] at yp;change p.side (v 2)=(!p.side (v 1)) at s1;change p.side (v 1)=false at xp;simp_all
  have lo:3≤j:=by omega
  have ph(i:Nat):p.side (v (i+1))=(!p.side (v i)):=p.flip _ (m i)
  have twice:p.side (v (j-2))=p.side (v j):=by
    have h:=ph (j-2);have k:=ph (j-2+1);rw [h,Bool.not_not] at k
    rw [show j-2+1+1=j by omega] at k;exact k.symm
  have aa:=full (v (j-2)) (m _) (twice.trans (eq.symm ▸ yp))
  have z:=aroundChord sg c mt f.oa f.ob f.ab lo lt bt aa (by change G (c.next t) (v j);rw [eq];exact edge)
  exact ban (by simpa [c,show n-2+1=n-1 by omega] using z)

theorem noFalseEdge {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(f:RimFrame G U n)(p:Phase f)
    (mid:exteriorSum f=n-2)(ban:¬Nonempty (Cycle G (n-1)))
    {x y:V}(mx:x∈f.c.s)(my:y∈f.c.s)(sx:p.side x=false)(sy:p.side y=false):¬G x y:=by
  classical
  intro edge
  let c:=f.c;let rx:=c.next x;let ry:=c.next y
  obtain ⟨lx,mlx,nx⟩:=incoming c x mx;obtain ⟨ly,mly,ny⟩:=incoming c y my
  have xy:x≠y:=fun e=>sg.1 _ (e ▸ edge)
  have lxy:lx≠ly:=fun e=>xy (nx.symm.trans ((congrArg c.next e).trans ny))
  have rxy:rx≠ry:=fun e=>xy ((c.inv x mx).symm.trans ((congrArg c.prev e).trans (c.inv y my)))
  have lxx:lx≠rx:=by have eq:=c.inv lx mlx;rw [nx] at eq;exact fun h=>c.diff x mx (h.symm.trans eq.symm)
  have lyy:ly≠ry:=by have eq:=c.inv ly mly;rw [ny] at eq;exact fun h=>c.diff y my (h.symm.trans eq.symm)
  have lxr:lx≠ry:=by intro h;have e:c.next ry=x:=(congrArg c.next h).symm.trans nx;exact phaseNoTwo sg big f p mid ban my (e.symm ▸ sg.2 _ _ edge)
  have lyr:ly≠rx:=by intro h;have e:c.next rx=y:=(congrArg c.next h).symm.trans ny;exact phaseNoTwo sg big f p mid ban mx (e.symm ▸ edge)
  have slx:p.side lx=true:=by have h:=p.flip _ mlx;change p.side (c.next lx)=_ at h;rw [nx,sx] at h;cases e:p.side lx <;> simp [e] at h ⊢
  have sly:p.side ly=true:=by have h:=p.flip _ mly;change p.side (c.next ly)=_ at h;rw [ny,sy] at h;cases e:p.side ly <;> simp [e] at h ⊢
  have srx:p.side rx=true:=by change p.side (c.next x)=_;rw [p.flip _ mx,sx];rfl
  have sry:p.side ry=true:=by change p.side (c.next y)=_;rw [p.flip _ my,sy];rfl
  have no:¬Nonempty (Cycle G ((n-2)+1)):=by rwa [show n-2+1=n-1 by omega]
  have negL:¬G f.b lx ∨ ¬G f.b ly:=by
    by_cases h:G f.b lx
    · exact .inr (fun q=>successorsApart sg c (by omega) no f.ob mlx mly lxy h q (by rw [nx,ny];exact edge))
    · exact .inl h
  let rev:=reverseFrame sg f;let rp:=reversePhase sg p
  have revx:rev.c.next rx=x:=c.inv x mx;have revy:rev.c.next ry=y:=c.inv y my
  have negR:¬G f.b rx ∨ ¬G f.b ry:=by
    by_cases h:G f.b rx
    · exact .inr (fun q=>successorsApart sg rev.c (by omega) no f.ob (c.inside _ mx) (c.inside _ my) rxy h q (by rw [revx,revy];exact edge))
    · exact .inl h
  have free(t:V)(m:t∈c.s)(side:p.side t=true)(empty:¬G f.b t):Free f t:=
    ⟨fun a=>by have h:=p.sideA _ m a;rw [h] at side;contradiction,empty⟩
  have haveTwo:∃u v,u∈c.s ∧ v∈c.s ∧ p.side u=true ∧ p.side v=true ∧ u≠v ∧ Free f u ∧ Free f v:=by
    rcases negL with l|l <;> rcases negR with r|r
    · exact ⟨lx,rx,mlx,c.inside _ mx,slx,srx,lxx,free _ mlx slx l,free _ (c.inside _ mx) srx r⟩
    · exact ⟨lx,ry,mlx,c.inside _ my,slx,sry,lxr,free _ mlx slx l,free _ (c.inside _ my) sry r⟩
    · exact ⟨ly,rx,mly,c.inside _ mx,sly,srx,lyr,free _ mly sly l,free _ (c.inside _ mx) srx r⟩
    · exact ⟨ly,ry,mly,c.inside _ my,sly,sry,lyy,free _ mly sly l,free _ (c.inside _ my) sry r⟩
  obtain ⟨u,v,mu,mv,su,sv,uv,fu,fv⟩:=haveTwo
  have full(z:V)(mz:z∈c.s)(s:p.side z=false):G f.a z:=by
    apply Classical.byContradiction;intro a
    have b:¬G f.b z:=fun bh=>by have h:=p.sideB _ mz bh;rw [h] at s;contradiction
    exact atMostTwoFree sg f p mid mu mv mz uv (fun eq=>by rw [eq,s] at su;contradiction)
      (fun eq=>by rw [eq,s] at sv;contradiction) fu fv ⟨a,b⟩
  have one:=forwardObstruction sg big f p ban full mlx my (nx.symm ▸ sx) sy (nx.symm ▸ edge)
  have two:=forwardObstruction sg big f p ban full mly mx (ny.symm ▸ sy) sx (ny.symm ▸ sg.2 _ _ edge)
  have three:=forwardObstruction sg big rev rp ban full (c.inside _ mx) my (revx.symm ▸ sx) sy (revx.symm ▸ edge)
  exact atMostTwoFree sg f p mid mlx mly (c.inside _ mx) lxy lxx lyr (free _ mlx slx one) (free _ mly sly two) (free _ (c.inside _ mx) srx three)
#print axioms noFalseEdge
end A5.HFS
