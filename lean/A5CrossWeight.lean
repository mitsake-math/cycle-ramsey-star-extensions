import A5CrossRows
namespace A5.CrossRows
open Components ColourWords
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem blueZero (u:List V):nWild (u.map (fun _=>Hue.blue))=0:=by
  induction u with|nil=>rfl|cons _ _ ih=>simpa only [List.map_cons,nWild,List.filter_cons,Bool.false_eq_true,if_false] using ih
def count (roots u:List V)(g:V→V→Hue):Nat:=((roots.map (fun r=>nWild (u.map (fun x=>g x r))))).sum
def multiplier (roots u:List V)(g:V→V→Hue)(w:Nat):Nat:=w^count roots u g
theorem paintSupported {u roots:List V}{m:Mark V}(p:m∈choices roots u.length):supported roots u (paint u m):=by
  cases m with
  | none=>intro _ _ h;exact False.elim (h rfl)
  | some q=>
    obtain ⟨r,c⟩:=q;obtain ⟨mr,_,_⟩:=choiceSome.mp p;intro x i h
    by_cases e:i=r
    · subst i;refine ⟨?_,mr⟩;apply Classical.byContradiction;intro no;exact h (by simp [paint,readOff no])
    · exact False.elim (h (by simp [paint,e]))
theorem paintExclusive (u:List V)(m:Mark V):exclusive (paint u m):=by
  cases m with
  | none=>intro _ _ _ _ h;exact False.elim (h rfl)
  | some q=>
    obtain ⟨r,c⟩:=q;intro x y i j hi hj
    have a:i=r:=Classical.byContradiction (fun e=>hi (by simp [paint,e]))
    have b:j=r:=Classical.byContradiction (fun e=>hj (by simp [paint,e]))
    exact a.trans b.symm
private theorem mapZero {A:Type}(l:List A):(l.map (fun _=>0)).sum=0:=by induction l with|nil=>rfl|cons _ _ ih=>simp [ih]
private theorem sumSpike (roots:List V)(nd:roots.Nodup)(r:V)(m:r∈roots)(c:Nat):
    (roots.map (fun z=>if z=r then c else 0)).sum=c:=by
  induction roots with
  | nil=>simp at m
  | cons z l ih=>
    obtain ⟨no,n⟩:=List.nodup_cons.mp nd
    by_cases e:z=r
    · subst z
      have eq:l.map (fun z=>if z=r then c else 0)=l.map (fun _=>0):=by
        apply List.map_inj_left.mpr;intro z mz;simp [show z≠r from fun q=>no (q ▸ mz)]
      have eq0:=mapZero l
      simp [eq,eq0]
    · have ml: r∈l:=(List.mem_cons.mp m).resolve_left (Ne.symm e);simp [e,ih n ml]
theorem paintMultiplier {roots u:List V}(nr:roots.Nodup)(nu:u.Nodup){m:Mark V}(p:m∈choices roots u.length)(w:Nat):
    multiplier roots u (paint u m) w=crossWeight w m:=by
  cases m with
  | none=>
    change w^((roots.map (fun _=>nWild (u.map (fun _=>Hue.blue)))).sum)=1;rw [blueZero]
    have e:=mapZero roots
    rw [e,Nat.pow_zero]
  | some q=>
    obtain ⟨r,c⟩:=q;obtain ⟨mr,le,_⟩:=choiceSome.mp p
    change w^((roots.map (fun z=>nWild (u.map (fun x=>paint u (some (r,c)) x z)))).sum)=w^nWild c
    apply congrArg (fun n=>w^n)
    have eq: (fun z=>nWild (u.map (fun x=>paint u (some (r,c)) x z)))=(fun z=>if z=r then nWild c else 0):=by
      funext z;by_cases e:z=r
      · subst z;simp [paint,mapRead nu c le]
      · simp [paint,e,blueZero]
    rw [eq,sumSpike roots nr r mr]
omit [DecidableEq V] in
theorem countSplit {roots u X Y:List V}(p:(X++Y).Perm u)(g:V→V→Hue)(f h:V→V→Hue)
    (left:∀x,x∈X→∀r,g x r=f x r)(right:∀x,x∈Y→∀r,g x r=h x r):
    count roots u g=count roots X f+count roots Y h:=by
  have per(r:V):nWild (u.map (fun x=>g x r))=nWild (X.map (fun x=>f x r))+nWild (Y.map (fun x=>h x r)):=by
    have z:=((p.map (fun x=>g x r)).filter (·==Hue.wild)).length_eq
    have lx: X.map (fun x=>g x r)=X.map (fun x=>f x r):=List.map_inj_left.mpr (fun x mx=>left x mx r)
    have ry: Y.map (fun x=>g x r)=Y.map (fun x=>h x r):=List.map_inj_left.mpr (fun x mx=>right x mx r)
    simp only [List.map_append,lx,ry,List.filter_append,List.length_append] at z;exact z.symm
  induction roots with
  | nil=>rfl
  | cons r l ih=>simp only [count,List.map_cons,List.sum_cons] at ih ⊢;rw [per r,ih];omega
#print axioms paintMultiplier
#print axioms countSplit
end A5.CrossRows
