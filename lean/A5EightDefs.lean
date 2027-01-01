import Std
namespace A5.Eight
abbrev P := Fin 3 → Fin 7 → Prop
abbrev Q := Fin 7 → Fin 7 → Prop
abbrev T := Sum (Fin 3) (Fin 7)
def und (q : Q) (i j : Fin 7) := if i<j then q i j else q j i
def step (t : Nat) (i : Fin 7) : Fin 7 := ⟨(i.val+t)%7,by omega⟩
def edge (p : P) (q : Q) : T → T → Prop
  | .inl x,.inr i | .inr i,.inl x => ¬p x i
  | .inr i,.inr j => und q i j
  | .inl _,.inl _ => False
structure Bad (p : P) (q : Q) : Prop where
 pin : p 0 0
 second : p 0 1 ∨ p 0 2 ∨ p 0 3 ∨ p 0 4 ∨ p 0 5 ∨ p 0 6
 tri : ∀ x a b c, [a,b,c].Nodup → p x a → p x b → p x c → False
 adj : ∀ x i, p x i → p x (step 1 i) → False
 shift : ∀ x a b t, (t=1 ∨ t=6) → a≠b → p x a → p x b → und q (step t a) (step t b)
 mid : ∀ x a t, t≠a → t≠step 1 a → t≠step 2 a → p x a → p x (step 2 a) → und q (step 1 a) t
 ring : ∀ a b c d e f g h, [a,b,c,d,e,f,g,h].Nodup → edge p q a b → edge p q b c → edge p q c d → edge p q d e →
   edge p q e f → edge p q f g → edge p q g h → edge p q h a → False
end A5.Eight
