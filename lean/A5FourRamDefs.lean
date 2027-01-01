import Std
namespace A5.FourRam
abbrev I:= Fin 6
abbrev P:= I→I→Prop
def undir (p:P) (i j:I) := if i.val≤j.val then p i j else p j i
structure Bad (p:P) : Prop where
  ban4 : ∀ a b c d,[a,b,c,d].Nodup →
    (undir p d a → undir p a b → undir p b c → undir p c d → False) ∧ (¬undir p d a → ¬undir p a b → ¬undir p b c → ¬undir p c d → False)
end A5.FourRam
