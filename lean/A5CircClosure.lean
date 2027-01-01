import A5OrePaths
namespace A5
variable {V : Type} {G : Graph V} {U : List V}

def addPair (G : Graph V) (a b : V) : Graph V := fun x y => G x y ∨ Pair a b x y

/-- The circumference threshold is stable under adding a missing edge whose
endpoints have degree sum at least the order of the induced graph. -/
theorem circumferenceClosure (s : Simple G) (nd : U.Nodup) {a b : V}
    (sum : U.length≤degOn G a U+degOn G b U) {n : Nat} (big : 3≤n)
    (c : Cycle (OnSet (addPair G a b) U) n) :
    Nonempty (Cycle (OnSet G U) n) ∨ Nonempty (Cycle (OnSet G U) (n+1)) := by
  classical
  by_cases keep : ∀x,x∈c.s → G x (c.next x)
  · exact .inl ⟨⟨c.s,c.nd,c.len,c.next,c.prev,c.inside,c.inv,c.diff,fun x m =>
      ⟨(c.edge x m).1,(c.edge x m).2.1,keep x m⟩,c.cut⟩⟩
  obtain ⟨x,mx,abs⟩ : ∃x,x∈c.s ∧ ¬G x (c.next x) := by
    apply Classical.byContradiction;intro no
    exact keep (fun x m => Classical.byContradiction (fun h => no ⟨x,m,h⟩))
  let y := c.next x
  have pair : Pair a b x y := ((c.edge x mx).2.2).resolve_left abs
  have my := c.inside x mx
  let f := iterateStep c.next y
  obtain ⟨ret,ndf,_⟩ := cycleTrace c my
  have fn : f n=y := ret
  have step (j : Nat) : c.next (f j)=f (j+1) := rfl
  have mem (j : Nat) : f j∈c.s := traceInside c my j
  have uniq (i j : Nat) (hi : i<n) (hj : j<n) (eq : f i=f j) : i=j := injectionRange ndf hi hj eq
  have last : f (n-1)=x := by
    have z : c.next (f (n-1))=y := by rw [step,show n-1+1=n by omega,fn]
    calc f (n-1) = c.prev (c.next (f (n-1))) := (c.inv _ (mem _)).symm
         _ = c.prev (c.next x) := congrArg c.prev z
         _ = x := c.inv _ mx
  have other (j : Nat) (hj : j<n-1) : G (f j) (f (j+1)) := by
    have t := (c.edge _ (mem j)).2.2
    rw [step] at t
    apply t.resolve_right
    intro e
    have rel : Pair x y (f j) (f (j+1)) := by
      unfold Pair at pair e ⊢
      rcases pair with ⟨xa,yb⟩|⟨xb,ya⟩
      · simpa [xa,yb] using e
      · simpa [xb,ya,or_comm] using e
    rcases rel with ⟨u,_⟩|⟨w0,v⟩
    · have h:=uniq j (n-1) (by omega) (by omega) (u.trans last.symm);omega
    · have h:=uniq (j+1) (n-1) (by omega) (by omega) (v.trans last.symm)
      have w:=uniq j 0 (by omega) (by omega) (by assumption);omega
  let p : RootPath G U y (n-1) :=
    ⟨f,rfl,fun i j hi hj eq => uniq i j (by omega) (by omega) eq,
      fun i _ => (c.edge _ (mem i)).1,other⟩
  have deg : U.length≤degOn G (p.f 0) U+degOn G (p.f (n-1)) U := by
    change U.length≤degOn G y U+degOn G (f (n-1)) U
    rw [last]
    rcases pair with ⟨xa,yb⟩|⟨xb,ya⟩
    · rw [xa,yb];omega
    · rwa [xb,ya]
  have h := oreCycleFromPath s nd p (by omega) deg
  rwa [show n-1+1=n by omega,show n-1+2=n+1 by omega] at h
#print axioms circumferenceClosure
end A5


