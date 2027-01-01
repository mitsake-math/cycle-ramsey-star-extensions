import Std
namespace A5.SevenCert
abbrev I := Fin 7
abbrev Coloring := Bool → I → I → Prop
def E (p : Coloring) (g : Bool) (i j : I) := if i.val ≤ j.val then p g i j else p g j i
structure Bad (p : Coloring) : Prop where
  cover : ∀ i j, i ≠ j → E p false i j ∨ E p true i j
  cycle : ∀ g a b c d e f, [a,b,c,d,e,f].Nodup → E p g f a → E p g a b → E p g b c → E p g c d → E p g d e → E p g e f → False
  fail : ∀ g x y u v a b c d e, [x,y,a,b,c,d,e].Nodup →
    (∀ i, i ∈ [a,b,c,d,e] → i ≠ u → ¬E p g x i) →
    (∀ i, i ∈ [a,b,c,d,e] → i ≠ v → ¬E p g y i) → False
end A5.SevenCert
