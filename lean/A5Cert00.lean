import A5SixDefs
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c1 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 5 → False :=
  (h 0 1 2 3 4 5 (by decide)).2
theorem c2 : p 0 5 → p 0 1 → p 1 2 → p 2 3 → p 3 4 → p 4 5 → False :=
  (h 0 1 2 3 4 5 (by decide)).1
theorem c3 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 4 5 → False :=
  (h 0 1 2 3 5 4 (by decide)).2
theorem c4 : p 0 4 → p 0 1 → p 1 2 → p 2 3 → p 3 5 → p 4 5 → False :=
  (h 0 1 2 3 5 4 (by decide)).1
theorem c5 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 5 → False :=
  (h 0 1 2 4 3 5 (by decide)).2
theorem c6 : p 0 5 → p 0 1 → p 1 2 → p 2 4 → p 3 4 → p 3 5 → False :=
  (h 0 1 2 4 3 5 (by decide)).1
theorem c7 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 3 5 → False :=
  (h 0 1 2 4 5 3 (by decide)).2
theorem c8 : p 0 3 → p 0 1 → p 1 2 → p 2 4 → p 4 5 → p 3 5 → False :=
  (h 0 1 2 4 5 3 (by decide)).1
theorem c9 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 4 → False :=
  (h 0 1 2 5 3 4 (by decide)).2
theorem c10 : p 0 4 → p 0 1 → p 1 2 → p 2 5 → p 3 5 → p 3 4 → False :=
  (h 0 1 2 5 3 4 (by decide)).1
theorem c11 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 3 4 → False :=
  (h 0 1 2 5 4 3 (by decide)).2
theorem c12 : p 0 3 → p 0 1 → p 1 2 → p 2 5 → p 4 5 → p 3 4 → False :=
  (h 0 1 2 5 4 3 (by decide)).1
theorem c13 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 5 → False :=
  (h 0 1 3 2 4 5 (by decide)).2
theorem c14 : p 0 5 → p 0 1 → p 1 3 → p 2 3 → p 2 4 → p 4 5 → False :=
  (h 0 1 3 2 4 5 (by decide)).1
theorem c15 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 4 5 → False :=
  (h 0 1 3 2 5 4 (by decide)).2
theorem c16 : p 0 4 → p 0 1 → p 1 3 → p 2 3 → p 2 5 → p 4 5 → False :=
  (h 0 1 3 2 5 4 (by decide)).1
theorem c17 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 5 → False :=
  (h 0 1 3 4 2 5 (by decide)).2
theorem c18 : p 0 5 → p 0 1 → p 1 3 → p 3 4 → p 2 4 → p 2 5 → False :=
  (h 0 1 3 4 2 5 (by decide)).1
theorem c19 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 2 5 → False :=
  (h 0 1 3 4 5 2 (by decide)).2
theorem c20 : p 0 2 → p 0 1 → p 1 3 → p 3 4 → p 4 5 → p 2 5 → False :=
  (h 0 1 3 4 5 2 (by decide)).1
theorem c21 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 4 → False :=
  (h 0 1 3 5 2 4 (by decide)).2
theorem c22 : p 0 4 → p 0 1 → p 1 3 → p 3 5 → p 2 5 → p 2 4 → False :=
  (h 0 1 3 5 2 4 (by decide)).1
theorem c23 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 2 4 → False :=
  (h 0 1 3 5 4 2 (by decide)).2
theorem c24 : p 0 2 → p 0 1 → p 1 3 → p 3 5 → p 4 5 → p 2 4 → False :=
  (h 0 1 3 5 4 2 (by decide)).1
theorem c25 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 5 → False :=
  (h 0 1 4 2 3 5 (by decide)).2
theorem c26 : p 0 5 → p 0 1 → p 1 4 → p 2 4 → p 2 3 → p 3 5 → False :=
  (h 0 1 4 2 3 5 (by decide)).1
theorem c27 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 3 5 → False :=
  (h 0 1 4 2 5 3 (by decide)).2
theorem c28 : p 0 3 → p 0 1 → p 1 4 → p 2 4 → p 2 5 → p 3 5 → False :=
  (h 0 1 4 2 5 3 (by decide)).1
theorem c29 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 5 → False :=
  (h 0 1 4 3 2 5 (by decide)).2
theorem c30 : p 0 5 → p 0 1 → p 1 4 → p 3 4 → p 2 3 → p 2 5 → False :=
  (h 0 1 4 3 2 5 (by decide)).1
theorem c31 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 2 5 → False :=
  (h 0 1 4 3 5 2 (by decide)).2
theorem c32 : p 0 2 → p 0 1 → p 1 4 → p 3 4 → p 3 5 → p 2 5 → False :=
  (h 0 1 4 3 5 2 (by decide)).1
theorem c33 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 2 3 → False :=
  (h 0 1 4 5 2 3 (by decide)).2
theorem c34 : p 0 3 → p 0 1 → p 1 4 → p 4 5 → p 2 5 → p 2 3 → False :=
  (h 0 1 4 5 2 3 (by decide)).1
theorem c35 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 2 3 → False :=
  (h 0 1 4 5 3 2 (by decide)).2
theorem c36 : p 0 2 → p 0 1 → p 1 4 → p 4 5 → p 3 5 → p 2 3 → False :=
  (h 0 1 4 5 3 2 (by decide)).1
theorem c37 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 4 → False :=
  (h 0 1 5 2 3 4 (by decide)).2
theorem c38 : p 0 4 → p 0 1 → p 1 5 → p 2 5 → p 2 3 → p 3 4 → False :=
  (h 0 1 5 2 3 4 (by decide)).1
theorem c39 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 3 4 → False :=
  (h 0 1 5 2 4 3 (by decide)).2
theorem c40 : p 0 3 → p 0 1 → p 1 5 → p 2 5 → p 2 4 → p 3 4 → False :=
  (h 0 1 5 2 4 3 (by decide)).1
theorem c41 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 2 4 → False :=
  (h 0 1 5 3 2 4 (by decide)).2
theorem c42 : p 0 4 → p 0 1 → p 1 5 → p 3 5 → p 2 3 → p 2 4 → False :=
  (h 0 1 5 3 2 4 (by decide)).1
theorem c43 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 2 4 → False :=
  (h 0 1 5 3 4 2 (by decide)).2
theorem c44 : p 0 2 → p 0 1 → p 1 5 → p 3 5 → p 3 4 → p 2 4 → False :=
  (h 0 1 5 3 4 2 (by decide)).1
theorem c45 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 2 3 → False :=
  (h 0 1 5 4 2 3 (by decide)).2
theorem c46 : p 0 3 → p 0 1 → p 1 5 → p 4 5 → p 2 4 → p 2 3 → False :=
  (h 0 1 5 4 2 3 (by decide)).1
theorem c47 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 2 3 → False :=
  (h 0 1 5 4 3 2 (by decide)).2
theorem c48 : p 0 2 → p 0 1 → p 1 5 → p 4 5 → p 3 4 → p 2 3 → False :=
  (h 0 1 5 4 3 2 (by decide)).1
theorem c49 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 5 → False :=
  (h 0 2 1 3 4 5 (by decide)).2
theorem c50 : p 0 5 → p 0 2 → p 1 2 → p 1 3 → p 3 4 → p 4 5 → False :=
  (h 0 2 1 3 4 5 (by decide)).1
theorem c51 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 4 5 → False :=
  (h 0 2 1 3 5 4 (by decide)).2
theorem c52 : p 0 4 → p 0 2 → p 1 2 → p 1 3 → p 3 5 → p 4 5 → False :=
  (h 0 2 1 3 5 4 (by decide)).1
theorem c53 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 5 → False :=
  (h 0 2 1 4 3 5 (by decide)).2
theorem c54 : p 0 5 → p 0 2 → p 1 2 → p 1 4 → p 3 4 → p 3 5 → False :=
  (h 0 2 1 4 3 5 (by decide)).1
theorem c55 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 3 5 → False :=
  (h 0 2 1 4 5 3 (by decide)).2
theorem c56 : p 0 3 → p 0 2 → p 1 2 → p 1 4 → p 4 5 → p 3 5 → False :=
  (h 0 2 1 4 5 3 (by decide)).1
theorem c57 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 4 → False :=
  (h 0 2 1 5 3 4 (by decide)).2
theorem c58 : p 0 4 → p 0 2 → p 1 2 → p 1 5 → p 3 5 → p 3 4 → False :=
  (h 0 2 1 5 3 4 (by decide)).1
theorem c59 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 3 4 → False :=
  (h 0 2 1 5 4 3 (by decide)).2
theorem c60 : p 0 3 → p 0 2 → p 1 2 → p 1 5 → p 4 5 → p 3 4 → False :=
  (h 0 2 1 5 4 3 (by decide)).1
theorem c61 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 4 → ¬ p 4 5 → False :=
  (h 0 2 3 1 4 5 (by decide)).2
theorem c62 : p 0 5 → p 0 2 → p 2 3 → p 1 3 → p 1 4 → p 4 5 → False :=
  (h 0 2 3 1 4 5 (by decide)).1
theorem c63 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 5 → ¬ p 4 5 → False :=
  (h 0 2 3 1 5 4 (by decide)).2
theorem c64 : p 0 4 → p 0 2 → p 2 3 → p 1 3 → p 1 5 → p 4 5 → False :=
  (h 0 2 3 1 5 4 (by decide)).1
theorem c65 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 1 4 → ¬ p 1 5 → False :=
  (h 0 2 3 4 1 5 (by decide)).2
theorem c66 : p 0 5 → p 0 2 → p 2 3 → p 3 4 → p 1 4 → p 1 5 → False :=
  (h 0 2 3 4 1 5 (by decide)).1
theorem c67 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 1 5 → ¬ p 1 4 → False :=
  (h 0 2 3 5 1 4 (by decide)).2
theorem c68 : p 0 4 → p 0 2 → p 2 3 → p 3 5 → p 1 5 → p 1 4 → False :=
  (h 0 2 3 5 1 4 (by decide)).1
theorem c69 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 5 → False :=
  (h 0 2 4 1 3 5 (by decide)).2
theorem c70 : p 0 5 → p 0 2 → p 2 4 → p 1 4 → p 1 3 → p 3 5 → False :=
  (h 0 2 4 1 3 5 (by decide)).1
theorem c71 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 5 → ¬ p 3 5 → False :=
  (h 0 2 4 1 5 3 (by decide)).2
theorem c72 : p 0 3 → p 0 2 → p 2 4 → p 1 4 → p 1 5 → p 3 5 → False :=
  (h 0 2 4 1 5 3 (by decide)).1
theorem c73 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 1 3 → ¬ p 1 5 → False :=
  (h 0 2 4 3 1 5 (by decide)).2
theorem c74 : p 0 5 → p 0 2 → p 2 4 → p 3 4 → p 1 3 → p 1 5 → False :=
  (h 0 2 4 3 1 5 (by decide)).1
theorem c75 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 1 5 → ¬ p 1 3 → False :=
  (h 0 2 4 5 1 3 (by decide)).2
theorem c76 : p 0 3 → p 0 2 → p 2 4 → p 4 5 → p 1 5 → p 1 3 → False :=
  (h 0 2 4 5 1 3 (by decide)).1
theorem c77 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 4 → False :=
  (h 0 2 5 1 3 4 (by decide)).2
theorem c78 : p 0 4 → p 0 2 → p 2 5 → p 1 5 → p 1 3 → p 3 4 → False :=
  (h 0 2 5 1 3 4 (by decide)).1
theorem c79 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 4 → ¬ p 3 4 → False :=
  (h 0 2 5 1 4 3 (by decide)).2
theorem c80 : p 0 3 → p 0 2 → p 2 5 → p 1 5 → p 1 4 → p 3 4 → False :=
  (h 0 2 5 1 4 3 (by decide)).1
theorem c81 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 1 3 → ¬ p 1 4 → False :=
  (h 0 2 5 3 1 4 (by decide)).2
theorem c82 : p 0 4 → p 0 2 → p 2 5 → p 3 5 → p 1 3 → p 1 4 → False :=
  (h 0 2 5 3 1 4 (by decide)).1
theorem c83 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 1 4 → ¬ p 1 3 → False :=
  (h 0 2 5 4 1 3 (by decide)).2
theorem c84 : p 0 3 → p 0 2 → p 2 5 → p 4 5 → p 1 4 → p 1 3 → False :=
  (h 0 2 5 4 1 3 (by decide)).1
theorem c85 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 5 → False :=
  (h 0 3 1 2 4 5 (by decide)).2
theorem c86 : p 0 5 → p 0 3 → p 1 3 → p 1 2 → p 2 4 → p 4 5 → False :=
  (h 0 3 1 2 4 5 (by decide)).1
theorem c87 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 4 5 → False :=
  (h 0 3 1 2 5 4 (by decide)).2
theorem c89 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 5 → False :=
  (h 0 3 1 4 2 5 (by decide)).2
theorem c90 : p 0 5 → p 0 3 → p 1 3 → p 1 4 → p 2 4 → p 2 5 → False :=
  (h 0 3 1 4 2 5 (by decide)).1
theorem c91 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 4 → False :=
  (h 0 3 1 5 2 4 (by decide)).2
theorem c92 : p 0 4 → p 0 3 → p 1 3 → p 1 5 → p 2 5 → p 2 4 → False :=
  (h 0 3 1 5 2 4 (by decide)).1
theorem c93 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 4 5 → False :=
  (h 0 3 2 1 4 5 (by decide)).2
theorem c95 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 4 5 → False :=
  (h 0 3 2 1 5 4 (by decide)).2
theorem c96 : p 0 4 → p 0 3 → p 2 3 → p 1 2 → p 1 5 → p 4 5 → False :=
  (h 0 3 2 1 5 4 (by decide)).1
theorem c97 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 5 → False :=
  (h 0 3 2 4 1 5 (by decide)).2
theorem c98 : p 0 5 → p 0 3 → p 2 3 → p 2 4 → p 1 4 → p 1 5 → False :=
  (h 0 3 2 4 1 5 (by decide)).1
theorem c99 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 4 → False :=
  (h 0 3 2 5 1 4 (by decide)).2
theorem c100 : p 0 4 → p 0 3 → p 2 3 → p 2 5 → p 1 5 → p 1 4 → False :=
  (h 0 3 2 5 1 4 (by decide)).1
theorem c101 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 5 → False :=
  (h 0 3 4 1 2 5 (by decide)).2
theorem c102 : p 0 5 → p 0 3 → p 3 4 → p 1 4 → p 1 2 → p 2 5 → False :=
  (h 0 3 4 1 2 5 (by decide)).1
theorem c103 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 1 2 → ¬ p 1 5 → False :=
  (h 0 3 4 2 1 5 (by decide)).2
theorem c104 : p 0 5 → p 0 3 → p 3 4 → p 2 4 → p 1 2 → p 1 5 → False :=
  (h 0 3 4 2 1 5 (by decide)).1
theorem c105 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 4 → False :=
  (h 0 3 5 1 2 4 (by decide)).2
theorem c106 : p 0 4 → p 0 3 → p 3 5 → p 1 5 → p 1 2 → p 2 4 → False :=
  (h 0 3 5 1 2 4 (by decide)).1
theorem c107 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 1 2 → ¬ p 1 4 → False :=
  (h 0 3 5 2 1 4 (by decide)).2
theorem c108 : p 0 4 → p 0 3 → p 3 5 → p 2 5 → p 1 2 → p 1 4 → False :=
  (h 0 3 5 2 1 4 (by decide)).1
theorem c109 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 5 → False :=
  (h 0 4 1 2 3 5 (by decide)).2
theorem c110 : p 0 5 → p 0 4 → p 1 4 → p 1 2 → p 2 3 → p 3 5 → False :=
  (h 0 4 1 2 3 5 (by decide)).1
theorem c111 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 5 → False :=
  (h 0 4 1 3 2 5 (by decide)).2
theorem c112 : p 0 5 → p 0 4 → p 1 4 → p 1 3 → p 2 3 → p 2 5 → False :=
  (h 0 4 1 3 2 5 (by decide)).1
theorem c113 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 5 → False :=
  (h 0 4 2 1 3 5 (by decide)).2
theorem c114 : p 0 5 → p 0 4 → p 2 4 → p 1 2 → p 1 3 → p 3 5 → False :=
  (h 0 4 2 1 3 5 (by decide)).1
theorem c115 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 5 → False :=
  (h 0 4 2 3 1 5 (by decide)).2
theorem c116 : p 0 5 → p 0 4 → p 2 4 → p 2 3 → p 1 3 → p 1 5 → False :=
  (h 0 4 2 3 1 5 (by decide)).1
theorem c117 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 5 → False :=
  (h 0 4 3 1 2 5 (by decide)).2
theorem c118 : p 0 5 → p 0 4 → p 3 4 → p 1 3 → p 1 2 → p 2 5 → False :=
  (h 0 4 3 1 2 5 (by decide)).1
theorem c119 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 5 → False :=
  (h 0 4 3 2 1 5 (by decide)).2
theorem c120 : p 0 5 → p 0 4 → p 3 4 → p 2 3 → p 1 2 → p 1 5 → False :=
  (h 0 4 3 2 1 5 (by decide)).1
theorem c121 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 0 1 2 3 4 6 (by decide)).2
theorem c122 : p 0 6 → p 0 1 → p 1 2 → p 2 3 → p 3 4 → p 4 6 → False :=
  (h 0 1 2 3 4 6 (by decide)).1
theorem c123 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 4 6 → False :=
  (h 0 1 2 3 6 4 (by decide)).2
theorem c124 : p 0 4 → p 0 1 → p 1 2 → p 2 3 → p 3 6 → p 4 6 → False :=
  (h 0 1 2 3 6 4 (by decide)).1
theorem c125 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 0 1 2 4 3 6 (by decide)).2
theorem c126 : p 0 6 → p 0 1 → p 1 2 → p 2 4 → p 3 4 → p 3 6 → False :=
  (h 0 1 2 4 3 6 (by decide)).1
theorem c127 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 3 6 → False :=
  (h 0 1 2 4 6 3 (by decide)).2
theorem c128 : p 0 3 → p 0 1 → p 1 2 → p 2 4 → p 4 6 → p 3 6 → False :=
  (h 0 1 2 4 6 3 (by decide)).1
theorem c129 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 4 → False :=
  (h 0 1 2 6 3 4 (by decide)).2
theorem c130 : p 0 4 → p 0 1 → p 1 2 → p 2 6 → p 3 6 → p 3 4 → False :=
  (h 0 1 2 6 3 4 (by decide)).1
theorem c131 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 3 4 → False :=
  (h 0 1 2 6 4 3 (by decide)).2
theorem c132 : p 0 3 → p 0 1 → p 1 2 → p 2 6 → p 4 6 → p 3 4 → False :=
  (h 0 1 2 6 4 3 (by decide)).1
theorem c133 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 6 → False :=
  (h 0 1 3 2 4 6 (by decide)).2
theorem c134 : p 0 6 → p 0 1 → p 1 3 → p 2 3 → p 2 4 → p 4 6 → False :=
  (h 0 1 3 2 4 6 (by decide)).1
theorem c135 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 4 6 → False :=
  (h 0 1 3 2 6 4 (by decide)).2
theorem c136 : p 0 4 → p 0 1 → p 1 3 → p 2 3 → p 2 6 → p 4 6 → False :=
  (h 0 1 3 2 6 4 (by decide)).1
theorem c137 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 6 → False :=
  (h 0 1 3 4 2 6 (by decide)).2
theorem c138 : p 0 6 → p 0 1 → p 1 3 → p 3 4 → p 2 4 → p 2 6 → False :=
  (h 0 1 3 4 2 6 (by decide)).1
theorem c139 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 6 → ¬ p 2 6 → False :=
  (h 0 1 3 4 6 2 (by decide)).2
theorem c140 : p 0 2 → p 0 1 → p 1 3 → p 3 4 → p 4 6 → p 2 6 → False :=
  (h 0 1 3 4 6 2 (by decide)).1
theorem c141 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 4 → False :=
  (h 0 1 3 6 2 4 (by decide)).2
theorem c142 : p 0 4 → p 0 1 → p 1 3 → p 3 6 → p 2 6 → p 2 4 → False :=
  (h 0 1 3 6 2 4 (by decide)).1
theorem c143 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 2 4 → False :=
  (h 0 1 3 6 4 2 (by decide)).2
theorem c144 : p 0 2 → p 0 1 → p 1 3 → p 3 6 → p 4 6 → p 2 4 → False :=
  (h 0 1 3 6 4 2 (by decide)).1
theorem c145 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 6 → False :=
  (h 0 1 4 2 3 6 (by decide)).2
theorem c146 : p 0 6 → p 0 1 → p 1 4 → p 2 4 → p 2 3 → p 3 6 → False :=
  (h 0 1 4 2 3 6 (by decide)).1
theorem c147 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 6 → ¬ p 3 6 → False :=
  (h 0 1 4 2 6 3 (by decide)).2
theorem c148 : p 0 3 → p 0 1 → p 1 4 → p 2 4 → p 2 6 → p 3 6 → False :=
  (h 0 1 4 2 6 3 (by decide)).1
theorem c149 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 6 → False :=
  (h 0 1 4 3 2 6 (by decide)).2
theorem c150 : p 0 6 → p 0 1 → p 1 4 → p 3 4 → p 2 3 → p 2 6 → False :=
  (h 0 1 4 3 2 6 (by decide)).1
theorem c151 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 6 → ¬ p 2 6 → False :=
  (h 0 1 4 3 6 2 (by decide)).2
theorem c152 : p 0 2 → p 0 1 → p 1 4 → p 3 4 → p 3 6 → p 2 6 → False :=
  (h 0 1 4 3 6 2 (by decide)).1
theorem c153 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 3 → False :=
  (h 0 1 4 6 2 3 (by decide)).2
theorem c154 : p 0 3 → p 0 1 → p 1 4 → p 4 6 → p 2 6 → p 2 3 → False :=
  (h 0 1 4 6 2 3 (by decide)).1
theorem c155 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 2 3 → False :=
  (h 0 1 4 6 3 2 (by decide)).2
theorem c156 : p 0 2 → p 0 1 → p 1 4 → p 4 6 → p 3 6 → p 2 3 → False :=
  (h 0 1 4 6 3 2 (by decide)).1
theorem c157 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 4 → False :=
  (h 0 1 6 2 3 4 (by decide)).2
theorem c158 : p 0 4 → p 0 1 → p 1 6 → p 2 6 → p 2 3 → p 3 4 → False :=
  (h 0 1 6 2 3 4 (by decide)).1
theorem c159 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 3 4 → False :=
  (h 0 1 6 2 4 3 (by decide)).2
theorem c160 : p 0 3 → p 0 1 → p 1 6 → p 2 6 → p 2 4 → p 3 4 → False :=
  (h 0 1 6 2 4 3 (by decide)).1
theorem c161 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 2 4 → False :=
  (h 0 1 6 3 2 4 (by decide)).2
theorem c162 : p 0 4 → p 0 1 → p 1 6 → p 3 6 → p 2 3 → p 2 4 → False :=
  (h 0 1 6 3 2 4 (by decide)).1
theorem c163 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 2 4 → False :=
  (h 0 1 6 3 4 2 (by decide)).2
theorem c164 : p 0 2 → p 0 1 → p 1 6 → p 3 6 → p 3 4 → p 2 4 → False :=
  (h 0 1 6 3 4 2 (by decide)).1
theorem c165 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 2 3 → False :=
  (h 0 1 6 4 2 3 (by decide)).2
theorem c166 : p 0 3 → p 0 1 → p 1 6 → p 4 6 → p 2 4 → p 2 3 → False :=
  (h 0 1 6 4 2 3 (by decide)).1
theorem c167 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 2 3 → False :=
  (h 0 1 6 4 3 2 (by decide)).2
theorem c168 : p 0 2 → p 0 1 → p 1 6 → p 4 6 → p 3 4 → p 2 3 → False :=
  (h 0 1 6 4 3 2 (by decide)).1
theorem c169 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 0 2 1 3 4 6 (by decide)).2
theorem c170 : p 0 6 → p 0 2 → p 1 2 → p 1 3 → p 3 4 → p 4 6 → False :=
  (h 0 2 1 3 4 6 (by decide)).1
theorem c171 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 4 6 → False :=
  (h 0 2 1 3 6 4 (by decide)).2
theorem c172 : p 0 4 → p 0 2 → p 1 2 → p 1 3 → p 3 6 → p 4 6 → False :=
  (h 0 2 1 3 6 4 (by decide)).1
theorem c173 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 0 2 1 4 3 6 (by decide)).2
theorem c174 : p 0 6 → p 0 2 → p 1 2 → p 1 4 → p 3 4 → p 3 6 → False :=
  (h 0 2 1 4 3 6 (by decide)).1
theorem c175 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 3 6 → False :=
  (h 0 2 1 4 6 3 (by decide)).2
theorem c176 : p 0 3 → p 0 2 → p 1 2 → p 1 4 → p 4 6 → p 3 6 → False :=
  (h 0 2 1 4 6 3 (by decide)).1
theorem c177 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 4 → False :=
  (h 0 2 1 6 3 4 (by decide)).2
theorem c178 : p 0 4 → p 0 2 → p 1 2 → p 1 6 → p 3 6 → p 3 4 → False :=
  (h 0 2 1 6 3 4 (by decide)).1
theorem c179 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 3 4 → False :=
  (h 0 2 1 6 4 3 (by decide)).2
theorem c180 : p 0 3 → p 0 2 → p 1 2 → p 1 6 → p 4 6 → p 3 4 → False :=
  (h 0 2 1 6 4 3 (by decide)).1
theorem c181 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 4 → ¬ p 4 6 → False :=
  (h 0 2 3 1 4 6 (by decide)).2
theorem c182 : p 0 6 → p 0 2 → p 2 3 → p 1 3 → p 1 4 → p 4 6 → False :=
  (h 0 2 3 1 4 6 (by decide)).1
theorem c183 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 6 → ¬ p 4 6 → False :=
  (h 0 2 3 1 6 4 (by decide)).2
theorem c184 : p 0 4 → p 0 2 → p 2 3 → p 1 3 → p 1 6 → p 4 6 → False :=
  (h 0 2 3 1 6 4 (by decide)).1
theorem c185 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 1 4 → ¬ p 1 6 → False :=
  (h 0 2 3 4 1 6 (by decide)).2
theorem c186 : p 0 6 → p 0 2 → p 2 3 → p 3 4 → p 1 4 → p 1 6 → False :=
  (h 0 2 3 4 1 6 (by decide)).1
theorem c187 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 4 → False :=
  (h 0 2 3 6 1 4 (by decide)).2
theorem c188 : p 0 4 → p 0 2 → p 2 3 → p 3 6 → p 1 6 → p 1 4 → False :=
  (h 0 2 3 6 1 4 (by decide)).1
theorem c189 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 6 → False :=
  (h 0 2 4 1 3 6 (by decide)).2
theorem c190 : p 0 6 → p 0 2 → p 2 4 → p 1 4 → p 1 3 → p 3 6 → False :=
  (h 0 2 4 1 3 6 (by decide)).1
theorem c191 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 6 → ¬ p 3 6 → False :=
  (h 0 2 4 1 6 3 (by decide)).2
theorem c192 : p 0 3 → p 0 2 → p 2 4 → p 1 4 → p 1 6 → p 3 6 → False :=
  (h 0 2 4 1 6 3 (by decide)).1
theorem c193 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 1 3 → ¬ p 1 6 → False :=
  (h 0 2 4 3 1 6 (by decide)).2
theorem c194 : p 0 6 → p 0 2 → p 2 4 → p 3 4 → p 1 3 → p 1 6 → False :=
  (h 0 2 4 3 1 6 (by decide)).1
theorem c195 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 1 6 → ¬ p 1 3 → False :=
  (h 0 2 4 6 1 3 (by decide)).2
theorem c196 : p 0 3 → p 0 2 → p 2 4 → p 4 6 → p 1 6 → p 1 3 → False :=
  (h 0 2 4 6 1 3 (by decide)).1
theorem c197 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 4 → False :=
  (h 0 2 6 1 3 4 (by decide)).2
theorem c198 : p 0 4 → p 0 2 → p 2 6 → p 1 6 → p 1 3 → p 3 4 → False :=
  (h 0 2 6 1 3 4 (by decide)).1
theorem c199 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 4 → ¬ p 3 4 → False :=
  (h 0 2 6 1 4 3 (by decide)).2
theorem c200 : p 0 3 → p 0 2 → p 2 6 → p 1 6 → p 1 4 → p 3 4 → False :=
  (h 0 2 6 1 4 3 (by decide)).1
theorem c201 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 1 3 → ¬ p 1 4 → False :=
  (h 0 2 6 3 1 4 (by decide)).2
theorem c202 : p 0 4 → p 0 2 → p 2 6 → p 3 6 → p 1 3 → p 1 4 → False :=
  (h 0 2 6 3 1 4 (by decide)).1
end A5.SixCert
