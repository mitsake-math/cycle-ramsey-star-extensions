import A5
namespace A5.App.FQuadSix
abbrev P:=Graph (Fin 6)
structure Bad (R B:P):Prop where
  rs:∀a b,R a b → R b a
  bs:∀a b,B a b → B b a
  co:∀i j,i≠j → R i j ∨ B i j
  nr:∀ a b c d e f,[a,b,c,d,e,f].Nodup → R a b → R b c → R c d → R d e → R e f → R f a → False
  nb:∀ a b c d,[a,b,c,d].Nodup → B a b → B b c → B c d → B d a → False
  fan:∀v (l:List (Fin 6)),l.Nodup → l.length=4 → (∀x,x∈l → B v x) → False
end A5.App.FQuadSix
