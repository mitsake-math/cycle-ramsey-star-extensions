import A5Triple
namespace A5
variable {V : Type} [DecidableEq V]
/-- A list of distinct representatives when combined with List.Nodup. -/
def GapFit : List (List V) → List V → Prop
  | [],[] => True
  | a::as,b::bs => b∈a ∧ GapFit as bs
  | _,_ => False

omit [DecidableEq V] in
theorem fitLength {ls : List (List V)} {xs : List V} (h : GapFit ls xs) : xs.length=ls.length := by
  induction ls generalizing xs with
  | nil => cases xs <;> first | rfl | exact False.elim h
  | cons a as ih =>
    cases xs with
    | nil => exact False.elim h
    | cons b bs => exact congrArg Nat.succ (ih h.2)

/-- First fill all but two lists without reusing any of the forbidden points. -/
theorem greedyFit (ls : List (List V)) (ban : List V)
    (capacity : ∀ a, a∈ls → a.Nodup ∧ ls.length+ban.length≤a.length) :
    ∃ xs, GapFit ls xs ∧ xs.Nodup ∧ ∀ x, x∈xs → x∉ban := by
  induction ls generalizing ban with
  | nil => exact ⟨[],True.intro,by simp,by simp⟩
  | cons a as ih =>
    obtain ⟨nd,cap⟩ := capacity a (by simp)
    obtain ⟨b,mb,nb⟩ := fresh (bans:=ban) nd (by simp at cap; omega)
    obtain ⟨xs,fit,nx,f⟩ := ih (b::ban) (by
      intro c mc; obtain ⟨nc,nl⟩ := capacity c (by simp [mc]); exact ⟨nc,by simp at *; omega⟩)
    refine ⟨b::xs,⟨mb,fit⟩,List.nodup_cons.mpr ⟨fun m => f b m (by simp),nx⟩,?_⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl|hx; exact nb
    exact fun t => f x hx (List.mem_cons_of_mem b t)

omit [DecidableEq V] in
/-- Reassign the representative of any particular list to a fresh value
in that list, freeing its former representative for another gap. -/
theorem exchangeFit {ls : List (List V)} {xs : List V} (f : GapFit ls xs) (nx : xs.Nodup)
    {z : V} (freshz : z∉xs) {a : List V} (ma : a∈ls) (za : z∈a) :
    ∃ y ys, y∈xs ∧ GapFit ls ys ∧ ys.Nodup ∧ y∉ys ∧ ∀ i, i∈ys → i=z ∨ i∈xs := by
  induction ls generalizing xs with
  | nil => simp at ma
  | cons b bs ih =>
    cases xs with
    | nil => exact False.elim f
    | cons i rest =>
      obtain ⟨ir,nr⟩ := List.nodup_cons.mp nx
      have zr : z∉rest := fun h => freshz (by simp [h])
      have zi : z≠i := fun e => freshz (by simp [e])
      rcases List.mem_cons.mp ma with rfl|tail
      · exact ⟨i,z::rest,by simp,⟨za,f.2⟩,List.nodup_cons.mpr ⟨zr,nr⟩,by simp [Ne.symm zi,ir],
          fun t mt => (List.mem_cons.mp mt).imp id (List.mem_cons_of_mem i)⟩
      obtain ⟨y,ys,my,new,ny,free,sub⟩ := ih f.2 nr zr tail
      have iy : i≠y := fun e => ir (e.symm ▸ my)
      have iy' : i∉ys := fun h => (sub i h).elim (Ne.symm zi) ir
      refine ⟨y,i::ys,by simp [my],⟨f.1,new⟩,List.nodup_cons.mpr ⟨iy',ny⟩,by simp [Ne.symm iy,free],?_⟩
      intro t mt
      rcases List.mem_cons.mp mt with rfl|mt; exact .inr (by simp)
      exact (sub t mt).imp id (List.mem_cons_of_mem i)

/-- Borderline Hall dichotomy used by the diagonal triple branch.
There are r+2 lists, all of size at least r, with two of size at least
r+1. Either they have distinct representatives, or their entire union
is contained in one (r+1)-set. No general Hall theorem is assumed. -/
theorem tightHall (A B : List V) (rest : List (List V)) (na : A.Nodup) (nb : B.Nodup)
    (la : rest.length+1≤A.length) (lb : rest.length+1≤B.length)
    (lc : ∀ t, t∈rest → t.Nodup ∧ rest.length≤t.length) :
    (∃ xs, GapFit (A::B::rest) xs ∧ xs.Nodup) ∨
    (∃ U : List V, U.Nodup ∧ U.length=rest.length+1 ∧ ∀ v, v∈(A::B::rest) → v⊆U) := by
  obtain ⟨xs,fit,nx,_⟩ := greedyFit rest [] (by simpa using lc)
  have lx := fitLength fit
  obtain ⟨u,au,ux⟩ := fresh (bans:=xs) na (by omega)
  by_cases possible : ∃ ws, GapFit (A::B::rest) ws ∧ ws.Nodup
  · exact .inl possible
  right
  let U := u::xs
  have nU : U.Nodup := List.nodup_cons.mpr ⟨ux,nx⟩
  have hU : U.length=rest.length+1 := by simp [U,lx]
  have bsub : B⊆U := by
    intro b mb
    apply Classical.byContradiction; intro off
    have no : b≠u ∧ b∉xs := by simpa [U] using off
    exact possible ⟨u::b::xs,⟨au,mb,fit⟩,by simp [Ne.symm no.1,ux,no.2,nx]⟩
  have fullB : ∀ a, a∈U → a∈B := fullBySize nb nU bsub (by have h := size_le nb bsub; omega)
  have bu := fullB u (by simp [U])
  have asub : A⊆U := by
    intro a ma
    apply Classical.byContradiction; intro off
    have no : a≠u ∧ a∉xs := by simpa [U] using off
    exact possible ⟨a::u::xs,⟨ma,bu,fit⟩,by simp [no.1,ux,no.2,nx]⟩
  have fullA : ∀ a, a∈U → a∈A := fullBySize na nU asub (by have h := size_le na asub; omega)
  refine ⟨U,nU,hU,?_⟩
  intro l ml
  rcases List.mem_cons.mp ml with rfl|ml; exact asub
  rcases List.mem_cons.mp ml with rfl|ml; exact bsub
  intro z mz
  apply Classical.byContradiction; intro off
  have no : z≠u ∧ z∉xs := by simpa [U] using off
  obtain ⟨y,ys,yx,f,ny,free,sub⟩ := exchangeFit fit nx no.2 ml mz
  have uy : u≠y := fun eq => ux (eq.symm ▸ yx)
  have un : u∉ys := fun m => (sub u m).elim (Ne.symm no.1) ux
  exact possible ⟨y::u::ys,⟨fullA y (by simp [U,yx]),bu,f⟩,by simp [Ne.symm uy,free,un,ny]⟩
#print axioms tightHall
end A5
