import A5MissingAccounting
namespace A5
set_option grind.warning false
set_option maxHeartbeats 2000000
variable {V : Type} [DecidableEq V] {G : Graph V}
def IndependentOn (G : Graph V) (A : List V) := ∀ i,i∈A → ∀ j,j∈A → ¬G i j

theorem completeExceptEnds (sg : Simple G) {A B : List V} (na : A.Nodup) (nb : B.Nodup)
    (dis : ∀i,i∈A → i∉B) (eq : A.length=B.length) (big : 2≤A.length)
    {a b : V} (ma:a∈A) (mb:b∈B)
    (all : ∀i,i∈A → ∀j,j∈B → (i≠a ∨ j≠b) → G i j) : Spans G (A++B) a b := by
  obtain ⟨z,mz,ne'⟩:=fresh (bans:=[a]) na (by simp;omega)
  have ne : z≠a:=by simpa using ne'
  obtain ⟨l,n,ll,sub⟩:=interiors na ma mz (Ne.symm ne)
  have e:=List.length_erase_of_mem mb
  have h:=spansFromInsert sg (Z:=B.erase b) na (nb.erase b)
    (fun i mi m=>dis i m (List.mem_of_mem_erase mi))
    (fun i j mi mj=>all i mi j (List.mem_of_mem_erase mj) (.inr (nb.mem_erase_iff.mp mj).1))
    n ll sub (by omega) (.inr (by omega))
  have fb : b∉A++B.erase b:=by
    intro w;rcases List.mem_append.mp w with w|w;exact dis _ w mb;exact nb.not_mem_erase w
  apply spansExt (spansLast sg h fb (all z mz b mb (.inl ne)))
  intro i;simp only [List.mem_cons,List.mem_append,nb.mem_erase_iff];grind

theorem balancedShrink (sg : Simple G) {A B : List V} (na : A.Nodup) (nb : B.Nodup)
    (dis : ∀i,i∈A → i∉B) (ind : IndependentOn G A)
    (budget : missed G A B+2≤A.length) {a b y z : V} (ma:a∈A) (mb:b∈B) (my:y∈B) (_ny:y≠b)
    (mz:z∈A) (no:¬G z y)
    (rec : ∀x,x∈A → x≠a → missed G (A.erase x) (B.erase y)+2≤(A.erase x).length →
      Spans G (A.erase x++B.erase y) a b) : Spans G (A++B) a b := by
  obtain ⟨x,mx,xa,univ⟩:=universalSpare na ma budget
  have c:=deleteTwoCost sg mx my mz no
  have le:=List.length_erase_of_mem mx
  have path:=rec x mx xa (by omega)
  have h:=missedErase (G:=G) B A y my
  rw [←missedSwap sg A B] at h
  have d:=neighborsPlusHoles G y A
  have k : 1<(A.filter (flagEdge G y)).length:=by change 1<degOn G y A;omega
  obtain ⟨v,vm,ne⟩:=fresh (bans:=[x]) (na.filter (flagEdge G y)) (by simpa using k)
  obtain ⟨va,vy⟩:=List.mem_filter.mp vm
  have vx : v≠x:=by simpa using ne
  have vb : v≠b:=fun e=>dis v va (e ▸ mb)
  have xo : x∉A.erase x++B.erase y := by
    intro m;rcases List.mem_append.mp m with m|m
    · exact na.not_mem_erase m
    · exact dis x mx (List.mem_of_mem_erase m)
  have yo : y∉A.erase x++B.erase y := by
    intro m;rcases List.mem_append.mp m with m|m
    · exact dis y (List.mem_of_mem_erase m) my
    · exact nb.not_mem_erase m
  have r:=spansInsertAfter (x:=x) (y:=y) path (List.mem_append_left _ (na.mem_erase_iff.mpr ⟨vx,va⟩)) vb xo yo
    (fun e=>dis x mx (e ▸ my)) (sg.2 _ _ ((flagEdge_iff ..).mp vy)) (sg.2 _ _ (univ y my))
    (fun t mt vt=>by
      rcases List.mem_append.mp mt with m|m
      · exact False.elim (ind v va t (List.mem_of_mem_erase m) vt)
      · exact univ t (List.mem_of_mem_erase m))
  apply spansExt r;intro i;simp only [List.mem_cons,List.mem_append,na.mem_erase_iff,nb.mem_erase_iff];grind

theorem denseBalancedPath (sg : Simple G) {A B : List V} (na : A.Nodup) (nb : B.Nodup)
    (dis : ∀i,i∈A → i∉B) (ia : IndependentOn G A) (ib : IndependentOn G B)
    (eq : A.length=B.length) (budget : missed G A B+2≤A.length) {a b:V} (ma:a∈A) (mb:b∈B) :
    Spans G (A++B) a b := by
  classical
  generalize hn:A.length=n
  induction n using Nat.strongRecOn generalizing A B a b with
  | ind n ih =>
    by_cases all : ∀i,i∈A → ∀j,j∈B → (i≠a ∨ j≠b) → G i j
    · exact completeExceptEnds sg na nb dis eq (by omega) ma mb all
    have bad : ∃i,i∈A ∧ ∃j,j∈B ∧ (i≠a ∨ j≠b) ∧ ¬G i j:=by
      apply Classical.byContradiction;intro w
      exact all (fun i mi j mj ne=>Classical.byContradiction (fun no=>w ⟨i,mi,j,mj,ne,no⟩))
    obtain ⟨i,mi,j,mj,ne,no⟩:=bad
    have dr (t :V) (m:t∈B) : t∉A:=fun h=>dis t h m
    have sub {D :List V} {t:V} (id:IndependentOn G D) :
        IndependentOn G (D.erase t) :=fun v mv j mj=>id v (List.mem_of_mem_erase mv) j (List.mem_of_mem_erase mj)
    rcases ne with ne|ne
    · have bud : missed G B A+2≤B.length := by rw [←missedSwap sg A B,←eq];exact budget
      have r:=balancedShrink sg nb na dr ib bud mb ma mi ne mj (fun e=>no (sg.2 _ _ e)) (fun x mx xb cap=>by
        have ex:=List.length_erase_of_mem mx;have ei:=List.length_erase_of_mem mi
        apply ih (B.erase x).length (by omega) (nb.erase x) (na.erase i)
          (fun t mt h=>dr t (List.mem_of_mem_erase mt) (List.mem_of_mem_erase h))
          (sub ib) (sub ia) (by omega) cap
          (nb.mem_erase_iff.mpr ⟨Ne.symm xb,mb⟩) (na.mem_erase_iff.mpr ⟨Ne.symm ne,ma⟩) rfl)
      exact spansExt (spansRev sg r) (fun t=>by simp [or_comm])
    · exact balancedShrink sg na nb dis ia budget ma mb mj ne mi no (fun x mx xa cap=>by
        have ex:=List.length_erase_of_mem mx;have ej:=List.length_erase_of_mem mj
        apply ih (A.erase x).length (by omega) (na.erase x) (nb.erase j)
          (fun t mt h=>dis t (List.mem_of_mem_erase mt) (List.mem_of_mem_erase h))
          (sub ia) (sub ib) (by omega) cap
          (na.mem_erase_iff.mpr ⟨Ne.symm xa,ma⟩) (nb.mem_erase_iff.mpr ⟨Ne.symm ne,mb⟩) rfl)
#print axioms denseBalancedPath
end A5



