import Std
namespace A5.SixCert
abbrev I := Fin 8
def E (p : I → I → Prop) (i j : I) := if i.val ≤ j.val then p i j else p j i
def Allowed (i j : I) := ¬ ((i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6))
def Valid (a b c d e f : I) := [a,b,c,d,e,f].Nodup ∧ Allowed f a ∧ Allowed a b ∧ Allowed b c ∧ Allowed c d ∧ Allowed d e ∧ Allowed e f
instance (a b c d e f : I) : Decidable (Valid a b c d e f) := by unfold Valid Allowed; infer_instance
def NoHex (p : I → I → Prop) := ∀ a b c d e f, Valid a b c d e f →
 (E p f a → E p a b → E p b c → E p c d → E p d e → E p e f → False) ∧
 (¬E p f a → ¬E p a b → ¬E p b c → ¬E p c d → ¬E p d e → ¬E p e f → False)
end A5.SixCert
