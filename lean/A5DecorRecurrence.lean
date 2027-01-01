import A5DecorEnum
namespace A5.Components
open TCount ColourWords CrossRows
variable {V:Type} [DecidableEq V]
private theorem appSum (x y:List Nat):(x++y).sum=x.sum+y.sum:=by induction x with|nil=>simp|cons a l ih=>simp [ih,Nat.add_assoc]
private theorem flatSum {A B:Type}(L:List A)(f:A→List B)(v:B→Nat):((L.flatMap f).map v).sum=(L.map (fun x=>((f x).map v).sum)).sum:=by
  induction L with|nil=>rfl|cons a l ih=>simp [appSum,ih]
private theorem mulSum {A:Type}(L:List A)(f:A→Nat)(c:Nat): (L.map (fun x=>c*f x)).sum=c*(L.map f).sum:=by
  induction L with|nil=>simp|cons a l ih=>simp [ih,Nat.mul_add]
private theorem rightSum {A:Type}(L:List A)(f:A→Nat)(c:Nat): (L.map (fun x=>f x*c)).sum=(L.map f).sum*c:=by
  simpa only [Nat.mul_comm] using mulSum L f c
private theorem constSum {A:Type}(L:List A)(c:Nat):(L.map (fun _=>c)).sum=L.length*c:=by
  induction L with|nil=>simp|cons a l ih=>simp [ih,Nat.add_mul,Nat.add_comm]
def factor (q n w:Nat):Nat:=1+q*((2+w)^n-1)
theorem decorCellSum {a:V}{l roots:List V}(nr:roots.Nodup)(nd:(a::l).Nodup)(X:Key a l)(v:List (Decor roots (rest (a::l) X.val)))(w:Nat):
    ((decorCell nd X v).map (decoWt w)).sum=connectedWeight a X.val (insideND X nd) w * factor roots.length X.val.length w*(v.map (decoWt w)).sum:=by
  let S:=(v.map (decoWt w)).sum
  let M:=(choices roots X.val.length).attach
  have h(L:Tmpl X.val)(m:{z // z∈choices roots X.val.length}):
      ((v.map (fun d=>glue (incl X) L m.val m.property d)).map (decoWt w)).sum=wt w L*crossWeight w m.val*S:=by
    rw [List.map_map];change (v.map (fun d=>decoWt w (glue (incl X) L m.val m.property d))).sum=_
    have e: (fun d=>decoWt w (glue (incl X) L m.val m.property d))=(fun d=>wt w L*crossWeight w m.val*decoWt w d):=funext (fun d=>glueWt nr (insideND X nd) (incl X) (anchoredCanonical nd (valid X)) L m.val m.property d w)
    rw [e,mulSum]
  have mm:(M.map (fun m=>crossWeight w m.val)).sum=factor roots.length X.val.length w:=by
    have e: M.map (fun m=>crossWeight w m.val)=(choices roots X.val.length).map (crossWeight w):=by simp [M]
    rw [e];exact totalCrossWeight .. 
  have per(L:Tmpl X.val):((M.flatMap (fun m=>v.map (fun d=>glue (incl X) L m.val m.property d))).map (decoWt w)).sum=wt w L*(factor roots.length X.val.length w*S):=by
    rw [flatSum];simp only [h];rw [rightSum,mulSum,mm,Nat.mul_assoc]
  unfold decorCell;rw [flatSum];change ((connL a X.val _).map (fun L=>((M.flatMap (fun m=>v.map (fun d=>glue (incl X) L m.val m.property d))).map (decoWt w)).sum)).sum=_
  simp only [per,rightSum];exact (Nat.mul_assoc ..).symm
def decoratedScalar (q w:Nat):(n:Nat)→Nat
  | 0=>1
  | j+1=>((List.range (j+1)).map (fun i=>binom j i*scalar w (i+1)*factor q (i+1) w*decoratedScalar q w (j-i))).sum
termination_by n=>n
decreasing_by omega
omit [DecidableEq V] in
theorem emptyWt (roots:List V)(w:Nat):decoWt w (emptyD roots)=1:=by
  have z:count roots ([]:List V) (emptyD roots).g=0:=by
    change (roots.map (fun _=>0)).sum=0;rw [constSum,Nat.mul_zero]
  simp [decoWt,emptyD,wt,edgeCount,multiplier] at z ⊢
  simp [count] at z
  change w^count roots ([]:List V) (emptyD roots).g=1;rw [show count roots ([]:List V) (emptyD roots).g=0 by simpa [count] using z,Nat.pow_zero]
theorem decorScalarCorrect {roots:List V}(nr:roots.Nodup)(w n:Nat):∀(u:List V)(nd:u.Nodup),u.length=n→
    ((enumD roots u nd).map (decoWt w)).sum=decoratedScalar roots.length w n:=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro u nd len;cases u with
    | nil=>simp at len;subst n;rw [enumD,decoratedScalar];simp [emptyWt]
    | cons a l=>
      have nval:l.length+1=n:=len
      let f(X:List V):=scalar w X.length*factor roots.length X.length w*decoratedScalar roots.length w ((a::l).length-X.length)
      have fixed(X:Key a l):((decorCell nd X (enumD roots (rest (a::l) X.val) (outsideND X nd))).map (decoWt w)).sum=f X.val:=by
        rw [decorCellSum nr]
        have b:=ih _ (show (rest (a::l) X.val).length<n by rw [←len];exact short nd X) _ (outsideND X nd) rfl
        have k:connectedWeight a X.val (insideND X nd) w=scalar w X.val.length:=by
          rcases X with ⟨X,m⟩;obtain ⟨t,mt,e⟩:=List.mem_map.mp (keyIff.mp m)
          change a::t=X at e;subst X;exact scalarCorrect w _ a t rfl _
        have c:=complementSize nd (valid X);have sz:=(anchoredSize (valid X)).1
        have same:(rest (a::l) X.val).length=(a::l).length-X.val.length:=by simp only [List.length_cons];omega
        rw [b,k,same]
      rw [enumD,flatSum]
      have e:((keysOf a l).attach.map (fun X=>((decorCell nd X (enumD roots (rest (a::l) X.val) (outsideND X nd))).map (decoWt w)).sum))=(keysOf a l).map f:=by
        apply Eq.trans (List.map_inj_left.mpr (fun X _=>fixed X) : _=(keysOf a l).attach.map (fun X=>f X.val));simp
      rw [e,←nval,decoratedScalar];unfold keysOf;rw [flatSum]
      apply congrArg List.sum;apply List.map_inj_left.mpr;intro i _
      have terms: (anchored a l i).map f=(anchored a l i).map (fun _=>scalar w (i+1)*factor roots.length (i+1) w*decoratedScalar roots.length w (l.length-i)):=by
        apply List.map_inj_left.mpr;intro X hx;have s:=(anchoredSize hx).1;simp [f,s]
      rw [terms,constSum];simp [anchored,subsCount,Nat.mul_assoc]
#print axioms decorCellSum
#print axioms decorScalarCorrect
end A5.Components
