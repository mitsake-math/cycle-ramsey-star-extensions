import A5Penultimate
namespace A5
namespace Pen
set_option grind.warning false
def pairs : List Nat→List (Nat×Nat)
  | []=>[]
  | a::l=>(l.map (fun b=>(a,b)))++pairs l
noncomputable def count (p:Graph Nat) (l:List (Nat×Nat)) := sumOn l (fun e=>if flagEdge p e.1 e.2 then 1 else 0)
noncomputable def pref (p:Graph Nat) (n i:Nat) := count p ((pairs (List.range n)).take i)
theorem addSumList (a b:List Nat): (a++b).sum=a.sum+b.sum:=by
  induction a with
  | nil=>simp
  | cons x l ih=>simp [ih,Nat.add_assoc]
theorem countPairs (p:Graph Nat) (l:List Nat) : count p (pairs l)=edgeCount p l:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have h:count p (l.map (fun b=>(a,b)))=degOn p a l:=by
      simpa [count,sumOn,List.map_map,Function.comp_def] using sumMark p a l
    change count p ((l.map (fun b=>(a,b)))++pairs l)=degOn p a l+edgeCount p l
    unfold count sumOn at h ih ⊢;rw [List.map_append,addSumList,h,ih]
theorem prefBound (p:Graph Nat) (n i:Nat):pref p n i≤i:=by
  unfold pref count;let l:=(pairs (List.range n)).take i
  have b:=sumConstantLe l (fun e=>if flagEdge p e.1 e.2 then 1 else 0) 1 (by intro t mt;dsimp only;split <;> decide)
  have k:l.length≤i:=by simp [l];omega
  rw [Nat.mul_one] at b;exact Nat.le_trans b k
theorem prefStep (p:Graph Nat) (n i x y:Nat)
    (eq:((pairs (List.range n)).take (i+1)).Perm ((x,y)::(pairs (List.range n)).take i)) :
    pref p n (i+1)=(if flagEdge p x y then 1 else 0)+pref p n i:=sumPerm eq _
structure Data (n:Nat) (p:Graph Nat) : Prop where
  symm : ∀x y,p x y → p y x
  rim : ∀i,i<n → p i ((i+1)%n)
  parity : ∃i j,i<j ∧ j<n ∧ i%2=j%2 ∧ p i j
  dense : (n-1)*(n-1)+4<4*count p (pairs (List.range n))
  ban : ∀(a:Nat) (l:List Nat),(a::l).length=n-1 → (a::l).Nodup → (a::l)⊆List.range n → Chain p a l a → False

section
variable {V:Type} [DecidableEq V]
theorem countermodel {G:Graph V} (sg:Simple G) {U:List V} (_nu:U.Nodup) (big:4≤U.length)
    (non:¬BipartiteOn (OnSet G U)) (dense:(U.length-1)*(U.length-1)+4<4*edgeCount G U)
    (ham:Cycle (OnSet G U) U.length) (no:¬Nonempty (Cycle (OnSet G U) (U.length-1))) :
    ∃p:Graph Nat,Data U.length p :=by
  classical
  obtain ⟨a,ma⟩:=List.exists_mem_of_length_pos (l:=ham.s) (by rw [ham.len];omega)
  let f:=iterateStep ham.next a
  obtain ⟨ret,nn,same⟩:=cycleTrace ham ma
  have inj {i j:Nat} (hi:i<U.length) (hj:j<U.length) (e:f i=f j):i=j:=injectionRange nn hi hj e
  have um (t:V) (m:t∈(List.range U.length).map f):t∈U:=(ham.edge t ((same t).mpr m)).1
  have p:((List.range U.length).map f).Perm U:=permSameLength nn (fun _ h=>um _ h) (by simp)
  let E (i j:Nat):=G (f i) (f j)
  have valid (i:Nat) (m:i<U.length):f i∈U:=um _ (List.mem_map.mpr ⟨i,List.mem_range.mpr m,rfl⟩)
  have hit (v:V) (mv:v∈U):∃i,i<U.length ∧ f i=v:=by
    obtain ⟨i,mi,e⟩:=List.mem_map.mp (p.mem_iff.mpr mv);exact ⟨i,List.mem_range.mp mi,e⟩
  let back (v:V):=if h:v∈U then Classical.choose (hit _ h) else 0
  have inv (v:V) (mv:v∈U) : back v<U.length ∧ f (back v)=v:=by
    simp only [back,dif_pos mv];exact Classical.choose_spec (hit _ mv)
  refine ⟨E,⟨fun i j e=>sg.2 _ _ e,?_,?_,?_,?_⟩⟩
  · intro i hi
    have adj: E i (i+1):=(ham.edge _ (traceInside ham ma i)).2.2
    by_cases lt:i+1<U.length
    · rwa [Nat.mod_eq_of_lt lt]
    · have eq:i+1=U.length:=by omega
      rw [eq,Nat.mod_self]
      change G (f i) (f (i+1)) at adj
      rw [eq,show f U.length=f 0 from ret] at adj;exact adj
  · apply Classical.byContradiction;intro bad;apply non;refine ⟨fun v=>decide (back v%2=1),?_⟩
    intro x y e same
    have hx:=inv _ e.1;have hy:=inv _ e.2.1
    have ev:E (back x) (back y):=by change G _ _;rw [hx.2,hy.2];exact e.2.2
    have pp:back x%2=back y%2:=by
      simp only [decide_eq_decide] at same;omega
    have neq:back x≠back y:=by
      intro eq;have z:=hx.2.symm.trans ((congrArg f eq).trans hy.2);exact sg.1 y (z ▸ e.2.2)
    rcases Nat.lt_or_gt_of_ne neq with lt|lt
    · exact bad ⟨_,_,lt,hy.1,pp,ev⟩
    · exact bad ⟨_,_,lt,hx.1,pp.symm,sg.2 _ _ ev⟩
  · rw [countPairs,←countEdgeMap (G:=E) (D:=G) f (fun _ _=>Iff.rfl),edgesPerm G sg p];exact dense
  · intro i l len nd su ch
    have sub:(i::i::l)⊆List.range U.length:=by intro j m;apply su;simp only [List.mem_cons] at m ⊢;grind
    obtain ⟨cy⟩:=closeChain nd len (by omega) (chainOnSupport ch sub)
    apply no;apply mapCycleOnSupport cy (by omega) f
    · intro k mk z mz e;exact inj (List.mem_range.mp (cy.edge _ mk).1) (List.mem_range.mp (cy.edge _ mz).1) e
    · intro k mk;have e:=cy.edge _ mk
      exact ⟨valid _ (List.mem_range.mp e.1),valid _ (List.mem_range.mp e.2.1),e.2.2⟩
end
#print axioms countermodel
end Pen
end A5



