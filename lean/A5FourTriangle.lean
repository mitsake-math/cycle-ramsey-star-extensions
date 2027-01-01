import A5FiniteSlots
import A5Gap4Cert
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1300000
variable {V : Type} [DecidableEq V]
def AtMostTwoOn (R : Graph V) (X U : List V) :=
  ∀ x, x∈X → ∀ a b c, a∈U → b∈U → c∈U → a≠b → a≠c → b≠c → R x a → R x b → ¬R x c

/-- A verified two-order finite selector closes a ten-cycle with four
exterior points and a three-vertex prescribed interior path. -/
theorem fourTriangle {R B : Graph V} (sb : Simple B) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {U X : List V} (nu : U.Nodup) (nx : X.Nodup) (lu : 9≤U.length) (lx : 4≤X.length)
    (off : ∀ x, x∈X → x∉U) (two : AtMostTwoOn R X U)
    {x y a b c : V} (mx : x∈X) (my : y∈X) (xy : x≠y) (abc : [a,b,c].Nodup) (si : [a,b,c]⊆U)
    (xa : B x a) (ab : B a b) (bc : B b c) (yc : B y c) : Nonempty (Cycle B 10) := by
  obtain ⟨f,inj,fs⟩ := freshSlots U [a,b,c] nu 6 (by simp; omega)
  obtain ⟨g,ginj,gs⟩ := freshSlots X [x,y] nx 2 (by simp; omega)
  let outs := [y,g 0,g 1,x]
  let o := entry (n:=4) outs (by simp [outs])
  have ndO : outs.Nodup := by
    have g0 := gs 0; have g1 := gs 1
    have g01 : g 0 ≠ g 1 := fun e => (by decide : (0:Fin 2)≠1) (ginj _ _ e)
    simp [outs]; simp at g0 g1; grind
  have oi (i : Fin 4) : o i∈X := by
    have m : o i∈outs := List.getElem_mem ..
    change o i∈[y,g 0,g 1,x] at m
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
    rcases m with h|h|h|h <;> rw [h] <;> first | exact my | exact mx | exact (gs _).1
  have oi' : ∀ i j, o i=o j → i=j := entryInj ndO _
  let p : Gap4.P := fun u i => R (o u) (f i)
  apply Classical.byContradiction; intro no; apply Gap4.impossible (p:=p)
  constructor
  · intro u i j k nd ri rj rk
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at nd
    exact two (o u) (oi u) (f i) (f j) (f k) (fs i).1 (fs j).1 (fs k).1
      (fun e => nd.1.1 (inj _ _ e)) (fun e => nd.1.2.1 (inj _ _ e)) (fun e => nd.2.1.1 (inj _ _ e)) ri rj rk
  intro h j k l i v w ord nd n1 n2 n3 n4 n5 n6
  have born (u : Fin 4) (t : Fin 6) (nr : ¬p u t) : B (o u) (f t) := (cover (o u) (f t) (fun eq => off (o u) (oi u) (eq ▸ (fs t).1))).resolve_left nr
  have h0 : o h=y := by rw [ord.1]; rfl
  have l3 : o l=x := by rw [ord.2.1]; rfl
  have no4 : [l,h,j,k].Nodup := by
    obtain ⟨rfl,rfl,h⟩ := ord; rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have nd4 := mapDistinct oi' no4
  have nd3 := mapDistinct inj nd
  apply no (tenRoute sb nd4 abc nd3 _ _ (l3 ▸ xa) ab bc (h0 ▸ yc) (born _ _ n1) (born _ _ n2)
    (born _ _ n3) (born _ _ n4) (born _ _ n5) (born _ _ n6))
  · intro t mt; simp at mt; rcases mt with rfl|rfl|rfl <;> exact (fs _).2
  intro t mt mm
  have ox : t∈X := by simp at mt; rcases mt with rfl|rfl|rfl|rfl <;> exact oi _
  apply off t ox
  have part : t∈[a,b,c] ∨ t∈[f i,f v,f w] := List.mem_append.mp (show t∈[a,b,c]++[f i,f v,f w] from mm)
  rcases part with m|m; exact si m
  simp at m; rcases m with rfl|rfl|rfl <;> exact (fs _).1
#print axioms fourTriangle
end A5

