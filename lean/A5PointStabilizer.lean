import A5OrdinaryCatalogBasis
namespace A5.FiniteCheck
open Components Equality BridgeTree
variable {V:Type}[DecidableEq V]
def Fixes (g:BGraph V)(P:List V)(f:V→V):Prop:=Bijective f ∧ EqualEdges g g f ∧ ∀z,z∈P→f z=z
def pointChoices(H:Host V)(g:BGraph V)(P:List V)(x:V):List V:=
  H.all.filter fun y=>decide (y∉P) && (degB H g x == degB H g y) && (nearCode H g x == nearCode H g y) &&
     P.all (fun z=>g x z==g y z)
def pointBound(H:Host V)(g:BGraph V)(P:List V):List V→Nat
  | []=>1
  | x::t=>(pointChoices H g P x).length*pointBound H g (x::P) t
theorem pointImage(H:Host V)(g:BGraph V){P:List V}{x:V}(xp:x∉P){f:V→V}(h:Fixes g P f):f x∈pointChoices H g P x:=by
  let e:Relabel V V:=⟨f,h.1.1,h.1.2⟩
  have d(z:V):degB H g z=degB H g (f z):=sumTransport H H e _ _ (fun y=>by change (if g z y then 1 else 0)=(if g (f z) (f y) then 1 else 0);rw [h.2.1 z y])
  have near:nearCode H g x=nearCode H g (f x):=sumTransport H H e _ _ (fun y=>by change (if g x y then 2^degB H g y else 0)=(if g (f x) (f y) then 2^degB H g (f y) else 0);rw [h.2.1 x y,d y])
  have np:f x∉P:=by intro z;exact xp ((h.1.1 x (f x) (h.2.2 _ z).symm) ▸ z)
  apply List.mem_filter.mpr;refine ⟨H.full _,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true]
  exact ⟨⟨⟨np,d _⟩,near⟩,fun z zm=>by simpa [h.2.2 z zm] using h.2.1 x z⟩
theorem fixFinite(H:Host V)(g:BGraph V)(P:List V):∃m, Counted (Fixes g P) m:=by
  classical obtain ⟨L,nl,_,h⟩:=allMaps H
            let T:=L.filter (fun f=>decide (Fixes g P f))
            exact ⟨T.length,T,nl.filter _,rfl,fun f=>by simp only [T,List.mem_filter,decide_eq_true_eq,h];exact ⟨And.right,fun b=>⟨b.1,b⟩⟩⟩
theorem pointFiber(g:BGraph V){P:List V}{x y:V}{e:V→V}(be:Fixes g P e)(ex:e x=y){m:Nat}
    (mc:Counted (Fixes g (x::P)) m):Counted (fun f=>Fixes g P f ∧ f x=y) m:=by
  apply countedMap mc (fun f z=>e (f z))
  · intro f h;refine ⟨⟨compBij be.1 h.1,fun i j=>(h.2.1 i j).trans (be.2.1 _ _),fun z zp=>?_⟩,?_⟩
    · change e (f z)=z;rw [h.2.2 z (List.mem_cons_of_mem _ zp),be.2.2 z zp]
    · change e (f x)=y;rw [h.2.2 x (by simp),ex]
  · intro f t _ _ eq;funext z;exact be.1.1 _ _ (congrFun eq z)
  · rintro f ⟨h,fx⟩
    let t:V→V:=fun z=>invF e be.1 (f z)
    have et(z:V):e (t z)=f z:=finv .. 
    refine ⟨t,⟨compBij (invBij be.1) h.1,?_,?_⟩,funext et⟩
    · intro i j;exact (h.2.1 i j).trans (by rw [←et i,←et j];exact (be.2.1 _ _).symm)
    · intro z zm;apply be.1.1;rw [et];rcases List.mem_cons.mp zm with rfl|z
      · exact fx.trans ex.symm
      · exact (h.2.2 _ z).trans (be.2.2 _ z).symm
theorem mapSumLe{A:Type}(I:List A)(u v:A→Nat)(ok:∀a,a∈I→u a≤v a):(I.map u).sum≤(I.map v).sum:=by
  induction I with
  | nil=>simp
  | cons a t ih=>simp only [List.map_cons,List.sum_cons];exact Nat.add_le_add (ok a (by simp)) (ih (fun b h=>ok b (by simp [h])))
theorem pointBoundSound(H:Host V)(g:BGraph V)(P X:List V)(nd:X.Nodup)(apart:∀z,z∈X→z∉P)(full:∀z,z∈P ∨ z∈X)
    {m:Nat}(mc:Counted (Fixes g P) m):m≤pointBound H g P X:=by
  classical
  induction X generalizing P m with
  | nil=>
    have q:Counted (Fixes g P) 1:=by
      refine ⟨[id],by simp,rfl,?_⟩;intro f;simp only [List.mem_singleton];constructor
      · rintro rfl;exact ⟨⟨fun _ _ e=>e,fun z=>⟨z,rfl⟩⟩,fun _ _=>rfl,fun _ _=>rfl⟩
      · intro h;funext z;exact h.2.2 z ((full z).resolve_right (by simp))
    exact Nat.le_of_eq (countedUnique mc q)
  | cons x X ih=>
    obtain ⟨c,cc⟩:=fixFinite H g (x::P)
    let I:=pointChoices H g P x
    let w(y:V):Nat:=if ∃f,Fixes g P f ∧ f x=y then c else 0
    have a:Counted (Fixes g P) (I.map w).sum:=by
      apply countedPartition I (H.nd.filter _) _ (fun f=>f x) _ (fun f h=>pointImage H g (apart _ (by simp)) h)
      intro y _
      by_cases h:∃f,Fixes g P f ∧ f x=y
      · obtain ⟨e,be,ex⟩:=h;simpa [w,show ∃f,Fixes g P f ∧ f x=y from ⟨e,be,ex⟩] using pointFiber g be ex cc
      · simp only [w,if_neg h];exact ⟨[],by simp,rfl,fun f=>⟨by simp,fun b=>False.elim (h ⟨f,b⟩)⟩⟩
    have s: (I.map w).sum≤I.length*c:=by
      rw [←cartConst I c];apply mapSumLe;intro z _;dsimp [w];split<;>omega
    have sub:c≤pointBound H g (x::P) X:=by
      apply ih (x::P) (List.nodup_cons.mp nd).2 _ _ cc
      · intro z zm mem;rcases List.mem_cons.mp mem with rfl|mp
        · exact (List.nodup_cons.mp nd).1 zm
        · exact apart z (by simp [zm]) mp
      · intro z;rcases full z with p|q
        · exact .inl (by simp [p])
        · rcases List.mem_cons.mp q with rfl|q
          · exact .inl (by simp)
          · exact .inr q
    rw [countedUnique mc a];exact Nat.le_trans s (Nat.mul_le_mul_left I.length sub)
theorem orbitWeightLower(N:Nat)(p:Entry)(X:List (Fin N))(nd:X.Nodup)(full:∀z,z∈X)
    (test:p.2.2*pointBound (finiteHost N) (fromBits N p.1) [] X=fac N):
    p.2.2≤(orbitList (finiteHost N) (graphOf N p)).length:=by
  let g:=fromBits N p.1;let H:=finiteHost N
  have c:=substitutionCount H g g (literalSimple ..) (literalSimple ..)
  have ec:Fixes g []=(fun f=>Bijective f ∧ EqualEdges g g f):=by funext f;apply propext;simp [Fixes]
  have b:=pointBoundSound H g [] X nd (by simp) (fun z=>.inr (full z)) (ec ▸ c)
  have s:=orbitStabilizer H g (literalSimple ..);rw [show H.all.length=N by simp [H,finiteHost],←test] at s
  have bpos:0<pointBound H g [] X:=by apply Nat.pos_of_ne_zero;intro z;change p.2.2*pointBound H g [] X=fac N at test;rw [z,Nat.mul_zero] at test;have t:=facPos N;omega
  have le:=Nat.mul_le_mul_left (orbitList H (rel g)).length b
  rw [s] at le;exact Nat.le_of_mul_le_mul_right le bpos
#print axioms pointBoundSound
#print axioms orbitWeightLower
end A5.FiniteCheck

