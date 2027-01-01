import Std
namespace A5.Gap3
abbrev P := Fin 3 → Fin 5 → Prop
structure Bad (p : P) : Prop where
  tri : ∀ x a b c, [a,b,c].Nodup → p x a → p x b → p x c → False
  bad : ∀ a b c i j, ([a,b,c].Nodup) → [i,j].Nodup → ¬p a i → ¬p b i → ¬p b j → ¬p c j → False
end A5.Gap3
