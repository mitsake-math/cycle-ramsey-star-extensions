import A5CrossCycle
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1300000
variable {V : Type} [DecidableEq V]

/-- Given two red cliques spanning the host, find the almost-separated
(n-1,k-1) partition, without assuming any statement about their crossings. -/
theorem fromRedCliques {R B : Graph V} (sr : Simple R) (sb : Simple B)
    (cover : ∀ i j, i≠j → R i j ∨ B i j) {k n : Nat} (hk : 3≤k) (hn : 2*k<n)
    (nr : ¬Nonempty (Cycle R n)) (nb : ¬Nonempty (Cycle B (2*k))) {u v : List V}
    (nu : u.Nodup) (nv : v.Nodup) (mem : ∀ i, i∈v ↔ i∉u) (cu : IsCliqueOn R u) (cv : IsCliqueOn R v)
    (ord : n-1+(k-1) ≤ u.length+v.length) (mid : 2*k-1≤u.length) :
    u.length+v.length=n-1+(k-1) ∧ Nonempty (RawLarge R n k) := by
  have dis (i : V) (mi : i∈v) : i∉u := (mem i).mp mi
  have back (i : V) (mi : i∈u) : i∉v := fun mv => dis i mv mi
  have ub : u.length<n := Nat.lt_of_not_ge (fun h => nr (cliqueCycle nu cu (by omega) h))
  have left (i x : V) (mi : i∈u) (mx : x∈v) (no : ¬R x i) : B x i :=
    (cover x i (by rintro rfl; exact dis _ mx mi)).resolve_left no
  by_cases full : u.length=n-1
  · have one (x : V) (mx : x∈v) (a b : V) (ma : a∈u) (mb : b∈u) (xa : R x a) (xb : R x b) : a=b :=
      Classical.byContradiction (fun ab => nr (forkCliqueCycle sr nu cu (dis _ mx) ma mb ab xa xb (by omega) (by omega)))
    have vs : v.length=k-1 := by
      by_cases big : k≤v.length
      · have cr : Cross B u v := by
          intro x mx a b ma mb ab
          by_cases xa : R x a
          · exact .inr (left b x mb mx (fun xb => ab (one x mx a b ma mb xa xb)))
          exact .inl (left a x ma mx xa)
        exact False.elim (nb (cycleFromGaps (k := k) (by omega) (gapTwo sb cr) nu nv dis (by omega) big))
      omega
    exact ⟨by omega,⟨⟨⟨u,v,full,vs,nu,nv,mem⟩,one⟩⟩⟩
  have vsz : k≤v.length := by omega
  have nodouble (a b x y : V) (ma : a∈u) (mb : b∈u) (mx : x∈v) (my : y∈v)
      (ax : R a x) (by' : R b y) (ab : a≠b) (xy : x≠y) : False := by
    have cyc := doubleCliqueCycle sr nu nv back cu cv ma mb mx my ab xy ax by'
      (t := u.length-2) (s := n-u.length-2) (by omega) (by omega)
    exact nr (by rwa [show u.length-2+(n-u.length-2)+4=n by omega] at cyc)
  have noCenter (a : V) (ma : a∈u) (core : ∀ i x, i∈u → x∈v → R i x → i=a) : False := by
    have sz := List.length_erase_of_mem ma
    apply nb (completeCrossCycle sb (k := k) (by omega) (nu.erase a) nv
      (fun x mx mi => dis _ mx (List.mem_of_mem_erase mi)) (by omega) vsz _)
    intro x i mx mi
    have m := List.mem_of_mem_erase mi
    exact left i x m mx (fun e => nu.not_mem_erase ((core i x m mx (sr.2 _ _ e)) ▸ mi))
  obtain ⟨a,ma,_⟩ := fresh (bans := []) nu (by simp; omega)
  have ex : ∃ a x, a∈u ∧ x∈v ∧ R a x := Classical.byContradiction (fun no =>
    noCenter a ma (fun i x mi mx e => False.elim (no ⟨i,x,mi,mx,e⟩)))
  obtain ⟨a,x,ma,mx,ax⟩ := ex
  have other : ∃ b y, b∈u ∧ y∈v ∧ R b y ∧ b≠a := Classical.byContradiction (fun no =>
    noCenter a ma (fun b y mb my e => Classical.byContradiction (fun ne => no ⟨b,y,mb,my,e,ne⟩)))
  obtain ⟨b,y,mb,my,bye,ba⟩ := other
  have eq : x=y := Classical.byContradiction (nodouble a b x y ma mb mx my ax bye (Ne.symm ba))
  subst y
  have center (i j : V) (mi : i∈u) (mj : j∈v) (e : R i j) : j=x := by
    by_cases ia : i=a
    · subst i; exact Classical.byContradiction (nodouble a b j x ma mb mj mx e bye (Ne.symm ba))
    exact Classical.byContradiction (nodouble i a j x mi ma mj mx e ax ia)
  have sz := List.length_erase_of_mem mx
  have vs : v.length=k := by
    by_cases big : k≤(v.erase x).length
    · apply False.elim
      apply nb (completeCrossCycle sb (k := k) (by omega) nu (nv.erase x)
        (fun t mt => dis t (List.mem_of_mem_erase mt)) (by omega) big _)
      intro j i mj mi
      have orig := List.mem_of_mem_erase mj
      exact left i j mi orig (fun e => nv.not_mem_erase ((center i j mi orig (sr.2 _ _ e)) ▸ mj))
    omega
  have us : u.length=n-2 := by omega
  have newMem (i : V) : i∈v.erase x ↔ i∉x::u := by
    rw [nv.mem_erase_iff,mem]; simp [and_comm]
  refine ⟨by omega,⟨⟨⟨x::u,v.erase x,by simp; omega,by omega,
    List.nodup_cons.mpr ⟨dis _ mx,nu⟩,nv.erase x,newMem⟩,?_⟩⟩⟩
  intro j mj i t mi mt e f
  change j∈v.erase x at mj; change i∈x::u at mi; change t∈x::u at mt
  have deny (a : V) (ma : a∈u) (e : R j a) : False :=
    nv.not_mem_erase ((center a j ma (List.mem_of_mem_erase mj) (sr.2 _ _ e)) ▸ mj)
  have ie : i=x := (List.mem_cons.mp mi).resolve_right (fun m => deny i m e)
  have te : t=x := (List.mem_cons.mp mt).resolve_right (fun m => deny t m f)
  exact ie.trans te.symm

theorem blueBipartiteRaw (H : Host V) {F R B : Graph V} {k n : Nat} (hk : 3≤k)
    (hn : 2*k<n) (odd : n%2=1) (order : H.all.length=CriticalSize n k)
    (s : Safe F R B n (2*k)) (bi : BipartiteOn B) : 3*k≤n ∧ Nonempty (RawLarge R n k) := by
  obtain ⟨u,v,nu,nv,mem,sz,cu,cv,_⟩ := bipartiteCliques H (fun i j ne => (s.2.2.1 i j ne).symm) bi
  simp [CriticalSize,odd] at order
  have left := Nat.le_max_left (n-1+(k-1)) (4*k-2)
  have right := Nat.le_max_right (n-1+(k-1)) (4*k-2)
  have helper := @fromRedCliques V _ R B s.1 s.2.1 s.2.2.1 k n hk hn s.2.2.2.2.1 s.2.2.2.2.2
  by_cases m : 2*k-1≤u.length
  · obtain ⟨ss,r⟩ := helper nu nv mem cu cv (by omega) m
    exact ⟨by omega,r⟩
  have rev (i : V) : i∈u ↔ i∉v := by rw [mem]; simp
  obtain ⟨ss,r⟩ := helper nv nu rev cv cu (by omega) (by omega)
  exact ⟨by omega,r⟩
#print axioms fromRedCliques
#print axioms blueBipartiteRaw
end A5

