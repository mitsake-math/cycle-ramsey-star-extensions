import A5HFSChords
namespace A5.HFS
variable {V:Type} [DecidableEq V]
private theorem oneZero {l:List V}{s:V→Nat}(cap:∀x,x∈l → s x≤1){a:V}(m:a∈l)(z:s a=0):
    sumOn l s+1≤l.length:=by
  have p:=List.perm_cons_erase m;have h:=sumPerm p s
  have d:=sumConstantLe (l.erase a) s 1 (fun x mx=>cap x (List.mem_of_mem_erase mx))
  change sumOn l s=s a+sumOn (l.erase a) s at h;have ll:=p.length_eq;simp [z,Nat.mul_one] at *;omega
private theorem twoZero {l:List V}{s:V→Nat}(cap:∀x,x∈l → s x≤1){a b:V}(ma:a∈l)(mb:b∈l)(ne:a≠b)
    (za:s a=0)(zb:s b=0):sumOn l s+2≤l.length:=by
  have p:=List.perm_cons_erase ma;have h:=sumPerm p s
  have b' : b∈l.erase a:=(List.mem_erase_of_ne (Ne.symm ne)).mpr mb
  have h':=oneZero (fun x mx=>cap x (List.mem_of_mem_erase mx)) b' zb
  change sumOn l s=s a+sumOn (l.erase a) s at h;have ll:=p.length_eq;simp [za] at *;omega
theorem hfsLemmaThreeChords {G:Graph V}(sg:Simple G){n:Nat}(c:Cycle G n)(big:7≤n)(ban:¬Nonempty (Cycle G (n-1)))
    {a:V}(ma:a∈c.s):
    let f:=iterateStep c.next a
    (n≤rimSum c a → G a (f (n-3)) ∧ G (f 1) (f 4)) ∧
    (n-1≤rimSum c a → G a (f (n-3)) ∨ G (f 1) (f 4)):=by
  classical
  let f:=iterateStep c.next a
  obtain ⟨ret,nd,_⟩:=cycleTrace c ma
  have m(i:Nat):f i∈c.s:=traceInside c ma i
  have ne:f 2≠f (n-3):=fun e=>by have ij:=injectionRange nd (i:=2) (j:=n-3) (by omega) (by omega) e;omega
  have two:¬G a (f 2):=noDistanceTwo c (by omega) ban ma
  have wr:c.next (c.next (f (n-3)))=f (n-1):=by change f (n-3+2)=_;rw [show n-3+2=n-1 by omega]
  have tail:¬G (f 1) (f (n-1)):=by
    have no:=noDistanceTwo c (by omega) ban (m (n-1))
    have eq:c.next (c.next (f (n-1)))=f 1:=by
      change c.next (f (n-1+1))=f 1;rw [show n-1+1=n by omega];exact congrArg c.next ret
    rw [eq] at no;exact fun e=>no (sg.2 _ _ e)
  have zfront (fail:¬G (f 1) (f 4)):slot c a (f 2)=0:=by
    change val G a (f 2)+val G (f 1) (f 4)=0;simp [val,flagEdge,two,fail]
  have zend (fail:¬G a (f (n-3))):slot c a (f (n-3))=0:=by
    change val G a (f (n-3))+val G (f 1) (c.next (c.next (f (n-3))))=0;rw [wr];simp [val,flagEdge,fail,tail]
  have cap(x:V)(mx:x∈c.s):slot c a x≤1:=slotBound sg c (by omega) ban ma mx
  constructor
  · intro hi;constructor
    · apply Classical.byContradiction;intro no;have z:=oneZero cap (m _) (zend no);rw [c.len,slotSum] at z;omega
    · apply Classical.byContradiction;intro no;have z:=oneZero cap (m _) (zfront no);rw [c.len,slotSum] at z;omega
  · intro hi;by_cases e:G a (f (n-3))
    · exact .inl e
    · right;apply Classical.byContradiction;intro no;have z:=twoZero cap (m _) (m _) ne (zfront no) (zend e);rw [c.len,slotSum] at z;omega
#print axioms hfsLemmaThreeChords
end A5.HFS
