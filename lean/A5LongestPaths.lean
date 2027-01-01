import A5EdgeAccounting
namespace A5
variable {V : Type}
structure RootPath (G : Graph V) (U : List V) (r : V) (L : Nat) where
  f : Nat → V
  first : f 0 = r
  unique : ∀ i j, i≤L → j≤L → f i=f j → i=j
  inside : ∀ i, i≤L → f i∈U
  edges : ∀ i, i<L → G (f i) (f (i+1))
namespace RootPath
variable {G : Graph V} {U : List V} {r : V} {L : Nat}
theorem lengthBound (p : RootPath G U r L) : L+1 ≤ U.length := by
  classical
  let w := (List.range (L+1)).map p.f
  have nd : w.Nodup := List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun mi mj ne e => ne (p.unique _ _ (by have := List.mem_range.mp mi;omega)
    (by have := List.mem_range.mp mj;omega) e)) List.nodup_range)
  have ss : w ⊆ U := by
    intro t mt;obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mt
    exact p.inside _ (by have := List.mem_range.mp hi;omega)
  simpa [w] using size_le nd ss

def single (s : Simple G) {a b : V} (ma : a∈U) (mb : b∈U) (e : G a b) : RootPath G U a 1 where
  f i := if i=0 then a else b
  first := by simp
  unique i j hi hj eq := by
    have ab : a≠b := by rintro rfl;exact s.1 a e
    split at eq <;> split at eq <;> first | omega | contradiction | exact (ab eq.symm).elim
  inside i _ := by split <;> assumption
  edges i hi := by
    have : i=0 := by omega
    simp [this,e]

def extendPath (p : RootPath G U r L) (v : V) (mv : v∈U)
    (off : ∀ i,i≤L → p.f i≠v) (e : G (p.f L) v) : RootPath G U r (L+1) where
  f i := if i≤L then p.f i else v
  first := by simpa using p.first
  unique i j hi hj eq := by
    split at eq <;> split at eq
    · exact p.unique _ _ (by omega) (by omega) eq
    · exact (off _ (by omega) eq).elim
    · exact (off _ (by omega) eq.symm).elim
    · omega
  inside i _ := by split;exact p.inside i (by omega);exact mv
  edges i hi := by
    by_cases h : i<L
    · simpa [show i≤L by omega,show i+1≤L by omega] using p.edges i h
    · have : i=L := by omega
      simpa [this,show ¬ L+1≤L by omega] using e

def turnIndex (L i j : Nat) := if j≤i then j else L+i+1-j

def turnPath (p : RootPath G U r L) (s : Simple G) {i : Nat} (hi : i<L)
    (adj : G (p.f i) (p.f L)) : RootPath G U r L where
  f j := p.f (turnIndex L i j)
  first := by simpa [turnIndex] using p.first
  inside j hj := p.inside _ (by unfold turnIndex;split <;> omega)
  unique a b ha hb eq := by
    have z := p.unique _ _ (by unfold turnIndex;split <;> omega) (by unfold turnIndex;split <;> omega) eq
    unfold turnIndex at z;split at z <;> split at z <;> omega
  edges j hj := by
    by_cases h : j<i
    · simpa [turnIndex,show j≤i by omega,show j+1≤i by omega] using p.edges j (by omega)
    by_cases h' : j=i
    · subst j;simpa [turnIndex,show ¬ i+1≤i by omega,show L+i+1-(i+1)=L by omega] using adj
    · have a := p.edges (L+i+1-(j+1)) (by omega)
      have e : L+i+1-(j+1)+1=L+i+1-j := by omega
      simp only [turnIndex,if_neg (show ¬j≤i by omega),if_neg (show ¬j+1≤i by omega)]
      rw [e] at a; exact s.2 _ _ a

theorem turnEnd (p : RootPath G U r L) (s : Simple G) {i : Nat} (hi : i<L)
    (adj : G (p.f i) (p.f L)) : (p.turnPath s hi adj).f L=p.f (i+1) := by
  change p.f (turnIndex L i L)=_;rw [turnIndex,if_neg (by omega),show L+i+1-L=i+1 by omega]
end RootPath

theorem maxNatWitness {P : Nat→Prop} {m : Nat} (h : ∃i,i≤m ∧ P i) :
    ∃ l,l≤m ∧ P l ∧ ∀ j,j≤m → P j → j≤l := by
  induction m with
  | zero => obtain ⟨i,hi,w⟩:=h;exact ⟨i,hi,w,by omega⟩
  | succ m ih =>
    by_cases top : P (m+1)
    · exact ⟨m+1,by omega,top,by omega⟩
    · have hh : ∃ i,i≤m ∧ P i := by
        obtain ⟨i,hi,w⟩:=h
        have ne : i≠m+1 := fun e => top (e▸w)
        exact ⟨i,by omega,w⟩
      obtain ⟨l,le,pl,mx⟩ := ih hh
      refine ⟨l,by omega,pl,fun j hj pj => mx j ?_ pj⟩
      have ne : j≠m+1 := fun e => top (e▸pj)
      omega
#print axioms RootPath.turnPath
end A5

