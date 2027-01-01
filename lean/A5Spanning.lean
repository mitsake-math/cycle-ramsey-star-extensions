import A5JoinPaths
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1600000
variable {V : Type} [DecidableEq V]
def Spans (G : Graph V) (U : List V) (a b : V) :=
  ∃ l, Chain G a l b ∧ (a::b::l).Nodup ∧ ∀ i, i∈a::b::l ↔ i∈U
omit [DecidableEq V] in
theorem spansExt {G : Graph V} {U W : List V} {a b : V} (p : Spans G U a b) (e : ∀ i,i∈U ↔ i∈W) : Spans G W a b := by
  obtain ⟨l,h,n,s⟩ := p; exact ⟨l,h,n,fun i => (s i).trans (e i)⟩
theorem spansRev {G : Graph V} (sg : Simple G) {U : List V} {a b : V} (p : Spans G U a b) : Spans G U b a := by
  obtain ⟨l,h,n,s⟩ := p
  have rn := (List.reverse_perm l).nodup_iff.mpr (List.nodup_cons.mp (List.nodup_cons.mp n).2).2
  exact ⟨l.reverse,chainReverse sg h,by simp only [List.nodup_cons,List.mem_reverse,List.mem_cons,not_or] at n ⊢; grind,
    fun i => by rw [←s i]; simp only [List.mem_cons,List.mem_reverse]; grind⟩
omit [DecidableEq V] in
theorem spansPush {G : Graph V} {U : List V} {a b z : V} (p : Spans G U a b) (f : z∉U) (ed : G z a) :
    Spans G (z::U) z b := by
  obtain ⟨l,h,n,s⟩ := p
  have fo : z∉a::b::l := fun q => f ((s z).mp q)
  exact ⟨a::l,⟨ed,h⟩,by simp only [List.nodup_cons,List.mem_cons,not_or] at n fo ⊢; grind,
    fun i => by simp only [List.mem_cons]; have eq := s i; simp only [List.mem_cons] at eq; grind⟩
theorem spansLast {G : Graph V} (sg : Simple G) {U : List V} {a b z : V} (p : Spans G U a b) (f : z∉U) (ed : G b z) :
    Spans G (z::U) a z := spansRev sg (spansPush (spansRev sg p) f (sg.2 _ _ ed))

theorem spansFromInsert {G : Graph V} (sg : Simple G) {W Z : List V} (nw : W.Nodup) (nz : Z.Nodup)
    (dis : ∀ t,t∈Z → t∉W) (cross : ∀ i j,i∈W → j∈Z → G i j) {a b : V} {l : List V}
    (n : (a::b::l).Nodup) (len : l.length+2=W.length) (sub : (a::b::l)⊆W)
    (cap : Z.length≤l.length+1) (tr : Chain G a l b ∨ Z.length=l.length+1) : Spans G (W++Z) a b := by
  obtain ⟨w,hw,nn,ll,ok⟩ := intersperseCross sg l Z n nz (fun j mj m => dis j mj (sub m))
    (fun i j mi mj => cross i j (sub mi) mj) cap tr
  have nr : (W++Z).Nodup := List.pairwise_append.mpr ⟨nw,nz,fun i mi j mj eq => dis j mj (eq ▸ mi)⟩
  have ss : (a::b::w)⊆W++Z := by
    intro i mi; apply List.mem_append.mpr; rcases List.mem_cons.mp mi with rfl|mi; exact .inl (sub (by simp))
    rcases List.mem_cons.mp mi with rfl|mi; exact .inl (sub (by simp))
    exact (ok i mi).imp (fun h => sub (by simp [h])) id
  exact ⟨w,hw,nn,fun i => ⟨fun m => ss m,fullBySize nn nr ss (by simp;omega) i⟩⟩

/-- W has one more point than Y, W misses at most one edge, all crossings
are present; Y may have no edges at all. Their join is Hamilton-connected.
This proves the special degree-sum application directly. -/
theorem oneFaultJoin {G : Graph V} (sg : Simple G) {W Y : List V} (nw : W.Nodup) (ny : Y.Nodup)
    (dis : ∀ t,t∈Y → t∉W) (cross : ∀ i j,i∈W → j∈Y → G i j) (len : W.length=Y.length+1)
    (big : 3≤Y.length) {u v : V} (mu : u∈W) (mv : v∈W) (uv : u≠v)
    (fault : ∀ i j,i∈W → j∈W → i≠j → ¬G i j → Pair u v i j)
    {a b : V} (ma : a∈W++Y) (mb : b∈W++Y) (ab : a≠b) : Spans G (W++Y) a b := by
  have start (p : V) (mp : p∈W) := oneFaultStart nw (by omega) mu mv uv fault mp
  have half (i j : V) (mi : i∈W) (mj : j∈Y) : Spans G (W++Y) i j := by
    obtain ⟨s,l,p,n,ll,sub⟩ := start i mi
    have sj : G s j := cross s j (sub (by simp)) mj
    have ej := List.length_erase_of_mem mj
    let Z := Y.erase j
    have p' := spansFromInsert sg (Z:=Z) nw (ny.erase j) (fun t mt => dis t (List.mem_of_mem_erase mt))
      (fun i t mi mt => cross i t mi (List.mem_of_mem_erase mt)) n ll sub (by unfold Z;omega) (.inl p)
    have f : j∉W++Z := by simp [Z,dis _ mj,ny.not_mem_erase]
    apply spansExt (spansLast sg p' f sj)
    intro t; simp only [List.mem_cons,List.mem_append,Z,ny.mem_erase_iff]; grind
  rcases List.mem_append.mp ma with ia|ia <;> rcases List.mem_append.mp mb with ib|ib
  · obtain ⟨l,n,ll,sub⟩ := interiors nw ia ib ab
    exact spansFromInsert sg nw ny dis cross n ll sub (by omega) (.inr (by omega))
  · exact half a b ia ib
  · exact spansRev sg (half b a ib ia)
  obtain ⟨s,l,p,n,ll,sub⟩ := start u mu
  let Z := (Y.erase a).erase b
  have ea := List.length_erase_of_mem ia
  have ba := ny.mem_erase_iff.mpr ⟨Ne.symm ab,ib⟩
  have eb := List.length_erase_of_mem ba
  have zz (t : V) : t∈Z ↔ t≠b ∧ t≠a ∧ t∈Y := by simp [Z,(ny.erase a).mem_erase_iff,ny.mem_erase_iff]
  have k := spansFromInsert sg (Z:=Z) nw ((ny.erase a).erase b) (fun t mt => dis t ((zz t).mp mt).2.2)
    (fun i t mi mt => cross i t mi ((zz t).mp mt).2.2) n ll sub (by unfold Z;omega) (.inl p)
  have f : a∉W++Z := by simp [zz,dis _ ia]
  have f' : b∉a::(W++Z) := by simp [zz,dis _ ib,Ne.symm ab]
  apply spansExt (spansLast sg (spansPush k f (sg.2 _ _ (cross _ _ mu ia))) f' (cross _ _ (sub (by simp)) ib))
  intro t; simp only [List.mem_cons,List.mem_append,zz]; grind
#print axioms oneFaultJoin
end A5
