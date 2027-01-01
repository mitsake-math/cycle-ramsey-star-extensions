import A5ActualTList
import A5EntirePartition
import A5PartitionDisjoint
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
def termT(k w:Nat):Nat:=binom (4*k-2) (2*k-1)/2*(1+(1+w)*((2*k-1)*(2*k-1)))
def termS(N n k w:Nat):Nat:=sFactor n k*binom N (k-1)*fixedFormula (n-1) (k-1) w
def regularZ(N n k w:Nat):Nat:=(if n%2=1 ∧ n≤3*k then termT k w else 0)+(if n%2=0 ∨ 3*k≤n then termS N n k w else 0)
omit [DecidableEq V] in
theorem frameAvailable(H:Host V){k:Nat}(hk:2≤k)(sz:H.all.length=4*k-2):Nonempty (TFrame H k):=by
  cases eq:H.all with
  | nil=>rw [eq] at sz;simp at sz;omega
  | cons a l=>
    have len:l.length=(2*k-2)+(2*k-2)+1:=by rw [eq,List.length_cons] at sz;omega
    exact ⟨⟨a,l,eq,len,hk⟩⟩
private theorem appendSum(l r:List Nat):(l++r).sum=l.sum+r.sum:=by induction l with|nil=>simp|cons a l ih=>simp [ih,Nat.add_assoc]
def CountsSafe(H:Host V)(n s w total:Nat):Prop:=∃L:List (Tmpl H.all),L.Nodup ∧
    (∀t,t∈L ↔ Safe t.wild t.red t.blue n s) ∧ (L.map (Components.wt w)).sum=total
theorem regularTotal (H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(away:¬(n=6 ∧ k=3))
    (ord:H.all.length=CriticalSize n k)(w:Nat):CountsSafe H n (2*k) w (regularZ H.all.length n k w):=by
  classical
  let tOK:=n%2=1 ∧ n≤3*k
  let sOK:=n%2=0 ∨ 3*k≤n
  have big:7≤n:=by omega
  have tc:∃L:List (Tmpl H.all),L.Nodup ∧ (∀t,t∈L ↔ tOK ∧ Nonempty (TShape t.red t.blue k)) ∧
      (L.map (Components.wt w)).sum=(if tOK then termT k w else 0):=by
    by_cases hit:tOK
    · obtain ⟨odd,lim⟩:=hit
      have sz:H.all.length=4*k-2:=by rw [CriticalSize,if_pos odd] at ord;omega
      obtain ⟨p⟩:=frameAvailable H (by omega:2≤k) sz
      refine ⟨p.graphs,p.distinct,?_,?_⟩
      · exact fun t=>by simpa only [show tOK from ⟨odd,lim⟩,true_and] using p.iffGraph t
      · rw [if_pos (show tOK from ⟨odd,lim⟩)];exact p.weight w
    · exact ⟨[],by simp,fun t=>by simp [hit],by simp [hit]⟩
  have sc:∃L:List (Tmpl H.all),L.Nodup ∧ (∀t,t∈L ↔ sOK ∧ (Nonempty (Large t.red t.blue n k) ∨ (n=2*k ∧ Nonempty (Large t.blue t.red n k)))) ∧
      (L.map (Components.wt w)).sum=(if sOK then termS H.all.length n k w else 0):=by
    by_cases hit:sOK
    · have sz:H.all.length=(n-1)+(k-1):=by
        have q:=ord;unfold CriticalSize at q;dsimp [sOK] at hit;split at q <;> omega
      have rs:=sSectorPolynomial H hk hn away sz w
      refine ⟨allS H (n:=n) (k:=k) sz,rs.1,fun t=>by simpa only [hit,true_and] using rs.2.1 t,?_⟩
      rw [if_pos hit];exact rs.2.2
    · exact ⟨[],by simp,fun t=>by simp [hit],by simp [hit]⟩
  obtain ⟨T,nt,mt,st⟩:=tc;obtain ⟨S,ns,ms,ss⟩:=sc
  refine ⟨T++S,List.pairwise_append.mpr ⟨nt,ns,?_⟩,?_,?_⟩
  · intro t tmem s smem eq;subst s
    obtain ⟨⟨odd,_⟩,⟨tshape⟩⟩:=(mt t).mp tmem
    rcases ((ms t).mp smem).2 with h|⟨same,_⟩
    · exact h.elim (fun large=>sNotT (oldOfLocal H t) large (by omega) tshape)
    · omega
  · intro t;rw [List.mem_append,mt,ms]
    simpa only [tOK,sOK,and_assoc] using (allTemplateShapes H (oldOfLocal H t) hk hn ord big).symm
  · rw [List.map_append,appendSum,st,ss];rfl
noncomputable def actualSafe(H:Host V)(n s:Nat):List (Tmpl H.all):=by
  classical exact (allT H.all H.nd).filter (fun t=>decide (Safe t.wild t.red t.blue n s))
theorem actualSafeIff(H:Host V)(n s:Nat)(t:Tmpl H.all):t∈actualSafe H n s ↔ Safe t.wild t.red t.blue n s:=by
  classical simp [actualSafe,allMem H.nd t]
theorem actualSafeND(H:Host V)(n s:Nat):(actualSafe H n s).Nodup:=by
  classical exact (allND H.nd).filter _
private theorem permWeight {A:Type}{x y:List A}(p:x.Perm y)(f:A→Nat):(x.map f).sum=(y.map f).sum:=by
  induction p with|nil=>rfl|cons a _ ih=>simp [ih]|swap a b l=>simp [Nat.add_left_comm]|trans _ _ h j=>exact h.trans j
theorem countsActual {H:Host V}{n s w total:Nat}(h:CountsSafe H n s w total):
    ((actualSafe H n s).map (Components.wt w)).sum=total:=by
  classical
  obtain ⟨L,nd,mem,wt⟩:=h
  have sub:L⊆actualSafe H n s:=fun x mx=>(actualSafeIff H n s x).mpr ((mem x).mp mx)
  have rev:actualSafe H n s⊆L:=fun x mx=>(mem x).mpr ((actualSafeIff H n s x).mp mx)
  have pp:=permSameLength nd sub (Nat.le_antisymm (size_le nd sub) (size_le (actualSafeND H n s) rev))
  exact (permWeight pp (Components.wt w)).symm.trans wt
theorem regularPolynomial (H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(away:¬(n=6 ∧ k=3))
    (ord:H.all.length=CriticalSize n k)(w:Nat):
    ((actualSafe H n (2*k)).map (Components.wt w)).sum=regularZ H.all.length n k w:=
  countsActual (regularTotal H hk hn away ord w)
#print axioms actualSafeIff
#print axioms actualSafeND
#print axioms regularPolynomial
#print axioms regularTotal
end A5.Components
