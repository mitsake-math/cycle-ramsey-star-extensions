import Std
namespace A5.SevenCirc
abbrev I:= Fin 7
abbrev P:= I→I→Prop
def undir (p:P) (i j:I) := if i.val≤j.val then p i j else p j i
structure Bad (p:P) : Prop where
  ban5 : ∀ a b c d e,[a,b,c,d,e].Nodup →
    (undir p e a → undir p a b → undir p b c → undir p c d → undir p d e → False) ∧ (¬undir p e a → ¬undir p a b → ¬undir p b c → ¬undir p c d → ¬undir p d e → False)
  ban6 : ∀ a b c d e f,[a,b,c,d,e,f].Nodup →
    (undir p f a → undir p a b → undir p b c → undir p c d → undir p d e → undir p e f → False) ∧ (¬undir p f a → ¬undir p a b → ¬undir p b c → ¬undir p c d → ¬undir p d e → ¬undir p e f → False)
  ban7 : ∀ a b c d e f g,[a,b,c,d,e,f,g].Nodup →
    (undir p g a → undir p a b → undir p b c → undir p c d → undir p d e → undir p e f → undir p f g → False) ∧ (¬undir p g a → ¬undir p a b → ¬undir p b c → ¬undir p c d → ¬undir p d e → ¬undir p e f → ¬undir p f g → False)
end A5.SevenCirc
