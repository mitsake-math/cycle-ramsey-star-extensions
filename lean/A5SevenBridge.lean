import A5SevenDefs
import A5RawSix
namespace A5.SevenCert
set_option grind.warning false
set_option maxHeartbeats 1500000

variable {V : Type} [DecidableEq V]
omit [DecidableEq V] in
private theorem symEdge {G : Graph V} (sym : ∀ i j, G i j → G j i) (idx : I → V) (i j : I)
    (p : Coloring) (g : Bool) (eq : ∀ i j, p g i j ↔ G (idx i) (idx j)) :
    E p g i j ↔ G (idx i) (idx j) := by
  unfold E; split
  · exact eq i j
  · exact (eq j i).trans ⟨sym _ _,sym _ _⟩

private theorem mkRaw {G : Graph V} (idx : I → V) (inj : ∀ i j, idx i = idx j → i=j)
    (H : Host V) (order : H.all.length = 7)
    (x y u v a b c d e : I) (nd : [x,y,a,b,c,d,e].Nodup)
    (noneX : ∀ i, i ∈ [a,b,c,d,e] → i ≠ u → ¬G (idx x) (idx i))
    (noneY : ∀ i, i ∈ [a,b,c,d,e] → i ≠ v → ¬G (idx y) (idx i)) :
    Nonempty (RawLarge G 6 3) := by
  let ins := [a,b,c,d,e]
  let U := ins.map idx
  let X := [idx x,idx y]
  have nd' : ([x,y,a,b,c,d,e].map idx).Nodup := List.pairwise_map.mpr (nd.imp (fun ne eq => ne (inj _ _ eq)))
  have nn : (X ++ U).Nodup := nd'
  obtain ⟨nx,nu,dis⟩ := List.pairwise_append.mp nn
  have mem (i : V) : i ∈ X ↔ i ∉ U := by
    constructor
    · exact fun mx mu => dis i mx i mu rfl
    intro mu
    apply Classical.byContradiction
    intro mx
    have add : (i :: (X ++ U)).Nodup := List.nodup_cons.mpr ⟨by simp [mx,mu],nn⟩
    have le := size_le add (w := H.all) (fun j _ => H.full j)
    change 8 ≤ H.all.length at le; omega
  let s : Split V 5 2 := ⟨U,X,rfl,rfl,nu,nx,mem⟩
  refine ⟨⟨s,?_⟩⟩
  intro t mt i j mi mj ti tj
  change t ∈ X at mt
  change i ∈ ins.map idx at mi
  change j ∈ ins.map idx at mj
  obtain ⟨i',m1,rfl⟩ := List.mem_map.mp mi
  obtain ⟨j',m2,rfl⟩ := List.mem_map.mp mj
  simp only [X,List.mem_cons,List.not_mem_nil,or_false] at mt
  rcases mt with rfl|mt
  · have ei : i' = u := Classical.byContradiction (fun ne => noneX i' m1 ne ti)
    have ej : j' = u := Classical.byContradiction (fun ne => noneX j' m2 ne tj)
    exact congrArg idx (ei.trans ej.symm)
  subst t
  have ei : i' = v := Classical.byContradiction (fun ne => noneY i' m1 ne ti)
  have ej : j' = v := Classical.byContradiction (fun ne => noneY j' m2 ne tj)
  exact congrArg idx (ei.trans ej.symm)

theorem reduceSeven (H : Host V) (order : H.all.length = 7) (noBad : ∀ {p}, Bad p → False)
    (F : Graph V) : SixStart F := by
  intro R B s
  obtain ⟨sr,sb,co,_,nr,nb⟩ := s
  let idx (i : I) : V := H.all[i.val]'(by have := i.isLt; omega)
  have inj (i j : I) (e : idx i = idx j) : i = j := by
    apply Fin.ext
    have pw := List.pairwise_iff_getElem.mp H.nd
    have ii : i.val < H.all.length := by rw [order]; exact i.isLt
    have jj : j.val < H.all.length := by rw [order]; exact j.isLt
    by_cases lt : i.val < j.val
    · exact False.elim (pw i.val j.val ii jj lt e)
    by_cases gt : j.val < i.val
    · exact False.elim (pw j.val i.val jj ii gt e.symm)
    omega
  let G : Bool → Graph V := fun g => if g then B else R
  let p : Coloring := fun g i j => G g (idx i) (idx j)
  have sg (g : Bool) : Simple (G g) := by cases g <;> first | exact sr | exact sb
  have ban (g : Bool) : ¬Nonempty (Cycle (G g) 6) := by cases g <;> first | exact nr | exact nb
  have edge (g : Bool) (i j : I) : E p g i j ↔ G g (idx i) (idx j) := symEdge (sg g).2 idx i j p g (fun _ _ => Iff.rfl)
  apply Classical.byContradiction
  intro no
  apply noBad (p := p)
  constructor
  · intro i j ne
    exact (co _ _ (fun e => ne (inj i j e))).imp (edge false i j).mpr (edge true i j).mpr
  · intro g a b c d e f nd fa ab bc cd de ef
    have nn : ([a,b,c,d,e,f].map idx).Nodup := List.pairwise_map.mpr (nd.imp (fun ne eq => ne (inj _ _ eq)))
    exact ban g (closeChain (a := idx a) (l := [idx b,idx c,idx d,idx e,idx f]) nn rfl (by decide)
      ⟨(edge _ _ _).mp ab,(edge _ _ _).mp bc,(edge _ _ _).mp cd,(edge _ _ _).mp de,(edge _ _ _).mp ef,(edge _ _ _).mp fa⟩)
  · intro g x y u v a b c d e nd ex ey
    have found := mkRaw (G := G g) idx inj H order x y u v a b c d e nd
      (fun i mi ne yes => ex i mi ne ((edge g x i).mpr yes))
      (fun i mi ne yes => ey i mi ne ((edge g y i).mpr yes))
    cases g
    · exact no (.inl found)
    · exact no (.inr found)
end A5.SevenCert
