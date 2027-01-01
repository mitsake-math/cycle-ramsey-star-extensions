import A5HeavyOutside
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1400000
variable {V:Type} [DecidableEq V] {G:Graph V}

/-- Trim a balanced pair to ANY prescribed number of vertices on either
side, keeping the two endpoints and a spanning path between them. -/
theorem balancedPathsOfLength (sg:Simple G) {A B:List V} (na:A.Nodup) (nb:B.Nodup)
    (dis:∀t,t∈A → t∉B) (ia:IndependentOn G A) (ib:IndependentOn G B) (eq:A.length=B.length)
    (budget:missed G A B+2≤A.length) {a b:V} (ma:a∈A) (mb:b∈B) {r:Nat} (lo:2≤r) (hi:r≤A.length) :
    ∃T:List V,T.Nodup ∧ T⊆A++B ∧ T.length=2*r ∧ Spans G T a b :=by
  classical
  have merge {X Y:List V} (nx:X.Nodup) (ny:Y.Nodup) (sx:X⊆A) (sy:Y⊆B) (lx:X.length=r) (ly:Y.length=r)
      (p:Spans G (X++Y) a b) : ∃T:List V,T.Nodup ∧ T⊆A++B ∧ T.length=2*r ∧ Spans G T a b:=by
    refine ⟨X++Y,List.pairwise_append.mpr ⟨nx,ny,fun i mi j mj e=>dis i (sx mi) (e ▸ sy mj)⟩,?_,by simp [lx,ly,Nat.two_mul],p⟩
    intro i m;exact List.mem_append.mpr ((List.mem_append.mp m).imp (fun h=>sx h) (fun h=>sy h))
  generalize hn:A.length=n
  induction n using Nat.strongRecOn generalizing A B with
  | ind n ih =>
    by_cases size:A.length=r
    · exact merge na nb (fun _ m=>m) (fun _ m=>m) size (by omega) (denseBalancedPath sg na nb dis ia ib eq budget ma mb)
    by_cases all : ∀i,i∈A → ∀j,j∈B → (i≠a ∨ j≠b) → G i j
    · obtain ⟨X,nx,mx,lx,sx⟩:=equalSubside na ma (by omega : 0<r) hi
      obtain ⟨Y,ny,my,ly,sy⟩:=equalSubside nb mb (by omega : 0<r) (by omega)
      exact merge nx ny sx sy lx ly (completeExceptEnds sg nx ny (fun t mt m=>dis t (sx mt) (sy m)) (by omega) (by omega) mx my
        (fun i mi j mj ne=>all i (sx mi) j (sy mj) ne))
    have ex : ∃i,i∈A ∧ ∃j,j∈B ∧ (i≠a ∨ j≠b) ∧ ¬G i j:=by
      apply Classical.byContradiction;intro z
      exact all (fun i mi j mj ne=>Classical.byContradiction (fun h=>z ⟨i,mi,j,mj,ne,h⟩))
    obtain ⟨i,mi,j,mj,ne,no⟩:=ex
    have cut : ∃x,x∈A ∧ x≠a ∧ ∃y,y∈B ∧ y≠b ∧ missed G (A.erase x) (B.erase y)+1≤missed G A B:=by
      rcases ne with ne|ne
      · obtain ⟨y,my,yb⟩:=fresh (bans:=[b]) nb (by simp;omega)
        refine ⟨i,mi,ne,y,my,by simpa using yb,?_⟩
        have k:=deleteTwoCost sg my mi mj (fun e=>no (sg.2 _ _ e))
        rw [missedSwap sg (B.erase y) (A.erase i),missedSwap sg B A] at k;exact k
      · obtain ⟨x,mx,xa⟩:=fresh (bans:=[a]) na (by simp;omega)
        exact ⟨x,mx,by simpa using xa,j,mj,ne,deleteTwoCost sg mx mj mi no⟩
    obtain ⟨x,mx,xa,y,my,yb,cost⟩:=cut
    have la:=List.length_erase_of_mem mx;have lb:=List.length_erase_of_mem my
    have ax:=na.mem_erase_iff.mpr ⟨Ne.symm xa,ma⟩;have by':=nb.mem_erase_iff.mpr ⟨Ne.symm yb,mb⟩
    have dis' (t:V) (m:t∈A.erase x) (q:t∈B.erase y):False:=dis t (List.mem_of_mem_erase m) (List.mem_of_mem_erase q)
    have extend : A.erase x++B.erase y⊆A++B :=by
      intro t m;exact List.mem_append.mpr ((List.mem_append.mp m).imp List.mem_of_mem_erase List.mem_of_mem_erase)
    have go:=ih (A.erase x).length (by omega) (na.erase x) (nb.erase y) dis'
      (fun i m j n=>ia i (List.mem_of_mem_erase m) j (List.mem_of_mem_erase n))
      (fun i m j n=>ib i (List.mem_of_mem_erase m) j (List.mem_of_mem_erase n))
      (by omega) (by omega) ax by' (by omega)
    obtain ⟨T,nT,sT,lT,p⟩:=go (fun nx ny sx sy lx ly ps=>by
      refine ⟨_,List.pairwise_append.mpr ⟨nx,ny,fun i mi j mj e=>dis' i (sx mi) (e ▸ sy mj)⟩,?_,by simp [lx,ly,Nat.two_mul],ps⟩
      intro i m;exact List.mem_append.mpr ((List.mem_append.mp m).imp (fun h=>sx h) (fun h=>sy h))) rfl
    exact ⟨T,nT,fun _ h=>extend (sT h),lT,p⟩
#print axioms balancedPathsOfLength
end A5

