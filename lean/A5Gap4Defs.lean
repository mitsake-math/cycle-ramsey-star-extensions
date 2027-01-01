import Std
namespace A5.Gap4
abbrev P := Fin 4 → Fin 6 → Prop
structure Bad (p : P) : Prop where
  tri : ∀ x a b c, [a,b,c].Nodup → p x a → p x b → p x c → False
  bad : ∀ a b c d i j k, (a=0 ∧ d=3 ∧ ((b=1 ∧ c=2) ∨ (b=2 ∧ c=1))) → [i,j,k].Nodup → ¬p a i → ¬p b i → ¬p b j → ¬p c j → ¬p c k → ¬p d k → False
end A5.Gap4
