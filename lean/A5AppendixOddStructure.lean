import A5DistributionEndpoint
namespace A5.AppOdd
set_option linter.unusedSectionVars false
set_option grind.warning false
variable {V : Type} [DecidableEq V]
theorem oddPairSomeBip (H : Host V) {F R B : Graph V} {n s : Nat}
    (hn : 4≤n) (hs : 3≤s) (le : s≤n) (order : H.all.length=2*n-2)
    (safe : Safe F R B n s) : BipartiteOn R ∨ BipartiteOn B := by
  classical
  by_cases rn : BipartiteOn R
  · exact .inl rn
  by_cases bn : BipartiteOn B
  · exact .inr bn
  exfalso
  have br : BrandtInput V := brandtFromHamiltonian (hfsFromPenultimate HFS.hfsPenultimateCertified)
  have eg := erdosGallaiProved V
  have circ := complementCircFromEvenRamsey (evenRamseyFromBrandt br)
  let N := H.all.length
  have large : 6≤H.all.length := by omega
  have eq : pairsN N=(N-1)*(n-1) := by
    have tw := pairsTwice N
    have v : N=2*(n-1) := by dsimp [N];omega
    calc
      pairsN N = (n-1)*(N-1) := by
        have Y : N*(N-1)=2*((n-1)*(N-1)) := calc
          _ = (2*(n-1))*(N-1) := congrArg (·*(N-1)) v
          _ = _ := Nat.mul_assoc .. 
        omega
      _ = _ := Nat.mul_comm .. 
  have cut {G : Graph V} (sg : Simple G) (ng : ¬BipartiteOn G) {d L:Nat} (d3:3≤d)
      (dL:d≤L) (h:pairsN N≤2*edgeCount G H.all) (cy:Nonempty (Cycle (OnSet G H.all) L)) :
      Nonempty (Cycle G d) := by
    obtain ⟨c⟩ := br G H.all sg H.nd large (biFull H ng) (brandtArithmetic _ _ large h) L d cy d3 dL
    exact weakenCycle c (fun _ _ e => e.2.2)
  have heavy {G : Graph V} (sg:Simple G) (ng:¬BipartiteOn G) {d:Nat} (d3:3≤d) (dn:d≤n)
      (h:pairsN N<2*edgeCount G H.all) : Nonempty (Cycle G d) := by
    obtain ⟨L,hl,c⟩:=eg G H.all sg H.nd n (by omega) (eq ▸ h)
    exact cut sg ng d3 (by omega) (by omega) c
  by_cases rh : pairsN N<2*edgeCount R H.all
  · exact safe.2.2.2.2.1 (heavy safe.1 rn (by omega) (Nat.le_refl n) rh)
  by_cases bh : pairsN N<2*edgeCount B H.all
  · exact safe.2.2.2.2.2 (heavy safe.2.1 bn hs le bh)
  have tot : pairsN N≤edgeCount R H.all+edgeCount B H.all := pairCoverage safe.2.2.1 H.all H.nd
  obtain ⟨L,hl,red|blue⟩ := circ H R safe.1 large
  · obtain ⟨c⟩:=red
    exact safe.2.2.2.2.1 (cut safe.1 rn (by omega) (by omega) (by omega) (fullSupport H c))
  · obtain ⟨c⟩:=blue
    obtain ⟨b⟩ : Nonempty (Cycle B L) := weakenCycle c (fun i j e=>(safe.2.2.1 i j e.1).resolve_left e.2)
    exact safe.2.2.2.2.2 (cut safe.2.1 bn hs (by omega) (by omega) (fullSupport H b))

structure Balanced (C D : Graph V) (n:Nat) where
  p : Split V (n-1) (n-1)
  c : V
  d : V
  pure : ∀ i j, (i∈p.u ↔ j∈p.u) → ¬D i j
  cross : ∀ i j, i∈p.u → j∈p.x → C i j → i=c ∧ j=d

theorem shapeOfBip (H:Host V) {F C D:Graph V} {t r n:Nat} (hn:4≤n)
    (ht:3≤t) (le:t≤n) (order:H.all.length=2*n-2) (s:Safe F C D t r)
    (bi:BipartiteOn D) : t=n ∧ Nonempty (Balanced C D n) := by
  obtain ⟨u,v,nu,nv,mem,len,cu,cv,pure⟩:=bipartiteCliques H (fun i j ne=>(s.2.2.1 i j ne).symm) bi
  have no:=s.2.2.2.2.1
  have bu : u.length<t := Nat.lt_of_not_ge (fun h=>no (cliqueCycle nu cu ht h))
  have bv : v.length<t := Nat.lt_of_not_ge (fun h=>no (cliqueCycle nv cv ht h))
  have su : u.length=n-1 :=by omega
  have sv : v.length=n-1 :=by omega
  have te : t=n :=by omega
  subst t
  have dis (i:V) (mi:i∈u) : i∉v :=fun mv=>(mem i).mp mv mi
  obtain ⟨w,_,_⟩:=fresh (bans:=[]) nu (by simp;omega)
  refine ⟨rfl,?_⟩
  by_cases ex : ∃c d,c∈u ∧ d∈v ∧ C c d
  · obtain ⟨c,d,mc,md,e⟩:=ex
    refine ⟨⟨⟨u,v,su,sv,nu,nv,mem⟩,c,d,pure,?_⟩⟩
    intro a b ma mb f; change a∈u at ma; change b∈v at mb
    by_cases ac:a=c
    · subst a;refine ⟨rfl,?_⟩
      exact Classical.byContradiction (fun bd=>no (forkCliqueCycle s.1 nv cv (dis c mc) mb md bd f e (by omega) (by omega)))
    by_cases bd:b=d
    · subst b;exact False.elim (no (forkCliqueCycle s.1 nu cu ((mem d).mp md) ma mc ac (s.1.2 _ _ f) (s.1.2 _ _ e) (by omega) (by omega)))
    have cyc:=doubleCliqueCycle s.1 nu nv dis cu cv ma mc mb md ac bd f e (t:=0) (s:=n-4) (by omega) (by omega)
    exact False.elim (no (by rwa [show 0+(n-4)+4=n by omega] at cyc))
  exact ⟨⟨⟨u,v,su,sv,nu,nv,mem⟩,w,w,pure,fun i j mi mj e=>False.elim (ex ⟨i,j,mi,mj,e⟩)⟩⟩

theorem flipSafe {F R B:Graph V} {n s:Nat} (h:Safe F R B n s) : Safe F B R s n :=
  ⟨h.2.1,h.1,fun a b ne=>(h.2.2.1 a b ne).symm,fun a b=>(h.2.2.2.1 a b).trans and_comm,
   h.2.2.2.2.2,h.2.2.2.2.1⟩

theorem oddPairShape (H:Host V) {F R B:Graph V} {n s:Nat} (hn:4≤n)
    (hs:3≤s) (le:s≤n) (order:H.all.length=2*n-2) (x:Safe F R B n s):
    Nonempty (Balanced R B n) ∨ (s=n ∧ Nonempty (Balanced B R n)) :=by
  rcases oddPairSomeBip H hn hs le order x with rb|bb
  · exact .inr (shapeOfBip H hn hs le order (flipSafe x) rb)
  · exact .inl (shapeOfBip H hn (by omega) (Nat.le_refl _) order x bb).2

theorem singleOfShape {F C D:Graph V} {n t r:Nat} (o:Safe F C D t r) (z:Balanced C D n): Single F:=by
  refine ⟨z.c,z.d,?_⟩
  intro i j e
  obtain ⟨c,d⟩:=(o.2.2.2.1 i j).mp e
  have diff:=fun h=>z.pure i j h d
  by_cases hi:i∈z.p.u
  · exact .inl (z.cross i j hi ((z.p.mem j).mpr (by grind)) c)
  exact .inr (z.cross j i (by grind) ((z.p.mem i).mpr hi) (o.1.2 _ _ c)).symm

theorem singleOfSafe (H:Host V) {F R B:Graph V} {n s:Nat} (hn:4≤n) (hs:3≤s)
    (le:s≤n) (order:H.all.length=2*n-2) (x:Safe F R B n s): Single F:=by
  rcases oddPairShape H hn hs le order x with z|⟨_,z⟩
  · exact singleOfShape x (Classical.choice z)
  · exact singleOfShape (flipSafe x) (Classical.choice z)
#print axioms oddPairSomeBip
#print axioms shapeOfBip
#print axioms oddPairShape
#print axioms singleOfShape
#print axioms singleOfSafe
end A5.AppOdd
