import A5Gap3Defs
namespace A5.Gap3
variable {p : P} (h : Bad p)
include h
theorem c1 (_x1 : p 0 0) (_x2 : p 0 1) (_x3 : p 0 2) : False := by
  exact h.tri 0 0 1 2 (by decide) _x1 _x2 _x3
theorem c2 (_x1 : p 0 0) (_x2 : p 0 1) (_x4 : p 0 3) : False := by
  exact h.tri 0 0 1 3 (by decide) _x1 _x2 _x4
theorem c3 (_x1 : p 0 0) (_x2 : p 0 1) (_x5 : p 0 4) : False := by
  exact h.tri 0 0 1 4 (by decide) _x1 _x2 _x5
theorem c4 (_x1 : p 0 0) (_x3 : p 0 2) (_x4 : p 0 3) : False := by
  exact h.tri 0 0 2 3 (by decide) _x1 _x3 _x4
theorem c5 (_x1 : p 0 0) (_x3 : p 0 2) (_x5 : p 0 4) : False := by
  exact h.tri 0 0 2 4 (by decide) _x1 _x3 _x5
theorem c6 (_x1 : p 0 0) (_x4 : p 0 3) (_x5 : p 0 4) : False := by
  exact h.tri 0 0 3 4 (by decide) _x1 _x4 _x5
theorem c7 (_x2 : p 0 1) (_x3 : p 0 2) (_x4 : p 0 3) : False := by
  exact h.tri 0 1 2 3 (by decide) _x2 _x3 _x4
theorem c8 (_x2 : p 0 1) (_x3 : p 0 2) (_x5 : p 0 4) : False := by
  exact h.tri 0 1 2 4 (by decide) _x2 _x3 _x5
theorem c9 (_x2 : p 0 1) (_x4 : p 0 3) (_x5 : p 0 4) : False := by
  exact h.tri 0 1 3 4 (by decide) _x2 _x4 _x5
theorem c10 (_x3 : p 0 2) (_x4 : p 0 3) (_x5 : p 0 4) : False := by
  exact h.tri 0 2 3 4 (by decide) _x3 _x4 _x5
theorem c11 (_x6 : p 1 0) (_x7 : p 1 1) (_x8 : p 1 2) : False := by
  exact h.tri 1 0 1 2 (by decide) _x6 _x7 _x8
theorem c12 (_x6 : p 1 0) (_x7 : p 1 1) (_x9 : p 1 3) : False := by
  exact h.tri 1 0 1 3 (by decide) _x6 _x7 _x9
theorem c13 (_x6 : p 1 0) (_x7 : p 1 1) (_x10 : p 1 4) : False := by
  exact h.tri 1 0 1 4 (by decide) _x6 _x7 _x10
theorem c14 (_x6 : p 1 0) (_x8 : p 1 2) (_x9 : p 1 3) : False := by
  exact h.tri 1 0 2 3 (by decide) _x6 _x8 _x9
theorem c15 (_x6 : p 1 0) (_x8 : p 1 2) (_x10 : p 1 4) : False := by
  exact h.tri 1 0 2 4 (by decide) _x6 _x8 _x10
theorem c16 (_x6 : p 1 0) (_x9 : p 1 3) (_x10 : p 1 4) : False := by
  exact h.tri 1 0 3 4 (by decide) _x6 _x9 _x10
theorem c17 (_x7 : p 1 1) (_x8 : p 1 2) (_x9 : p 1 3) : False := by
  exact h.tri 1 1 2 3 (by decide) _x7 _x8 _x9
theorem c18 (_x7 : p 1 1) (_x8 : p 1 2) (_x10 : p 1 4) : False := by
  exact h.tri 1 1 2 4 (by decide) _x7 _x8 _x10
theorem c19 (_x7 : p 1 1) (_x9 : p 1 3) (_x10 : p 1 4) : False := by
  exact h.tri 1 1 3 4 (by decide) _x7 _x9 _x10
theorem c20 (_x8 : p 1 2) (_x9 : p 1 3) (_x10 : p 1 4) : False := by
  exact h.tri 1 2 3 4 (by decide) _x8 _x9 _x10
theorem c21 (_x11 : p 2 0) (_x12 : p 2 1) (_x13 : p 2 2) : False := by
  exact h.tri 2 0 1 2 (by decide) _x11 _x12 _x13
theorem c22 (_x11 : p 2 0) (_x12 : p 2 1) (_x14 : p 2 3) : False := by
  exact h.tri 2 0 1 3 (by decide) _x11 _x12 _x14
theorem c23 (_x11 : p 2 0) (_x12 : p 2 1) (_x15 : p 2 4) : False := by
  exact h.tri 2 0 1 4 (by decide) _x11 _x12 _x15
theorem c24 (_x11 : p 2 0) (_x13 : p 2 2) (_x14 : p 2 3) : False := by
  exact h.tri 2 0 2 3 (by decide) _x11 _x13 _x14
theorem c25 (_x11 : p 2 0) (_x13 : p 2 2) (_x15 : p 2 4) : False := by
  exact h.tri 2 0 2 4 (by decide) _x11 _x13 _x15
theorem c26 (_x11 : p 2 0) (_x14 : p 2 3) (_x15 : p 2 4) : False := by
  exact h.tri 2 0 3 4 (by decide) _x11 _x14 _x15
theorem c27 (_x12 : p 2 1) (_x13 : p 2 2) (_x14 : p 2 3) : False := by
  exact h.tri 2 1 2 3 (by decide) _x12 _x13 _x14
theorem c28 (_x12 : p 2 1) (_x13 : p 2 2) (_x15 : p 2 4) : False := by
  exact h.tri 2 1 2 4 (by decide) _x12 _x13 _x15
theorem c29 (_x12 : p 2 1) (_x14 : p 2 3) (_x15 : p 2 4) : False := by
  exact h.tri 2 1 3 4 (by decide) _x12 _x14 _x15
theorem c30 (_x13 : p 2 2) (_x14 : p 2 3) (_x15 : p 2 4) : False := by
  exact h.tri 2 2 3 4 (by decide) _x13 _x14 _x15
theorem c31 (_x1 : ¬ p 0 0) (_x6 : ¬ p 1 0) (_x7 : ¬ p 1 1) (_x12 : ¬ p 2 1) : False := by
  exact h.bad 0 1 2 0 1 (by decide) (by decide) _x1 _x6 _x7 _x12
theorem c32 (_x1 : ¬ p 0 0) (_x6 : ¬ p 1 0) (_x8 : ¬ p 1 2) (_x13 : ¬ p 2 2) : False := by
  exact h.bad 0 1 2 0 2 (by decide) (by decide) _x1 _x6 _x8 _x13
theorem c33 (_x1 : ¬ p 0 0) (_x6 : ¬ p 1 0) (_x9 : ¬ p 1 3) (_x14 : ¬ p 2 3) : False := by
  exact h.bad 0 1 2 0 3 (by decide) (by decide) _x1 _x6 _x9 _x14
theorem c34 (_x1 : ¬ p 0 0) (_x6 : ¬ p 1 0) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) : False := by
  exact h.bad 0 1 2 0 4 (by decide) (by decide) _x1 _x6 _x10 _x15
theorem c35 (_x2 : ¬ p 0 1) (_x7 : ¬ p 1 1) (_x6 : ¬ p 1 0) (_x11 : ¬ p 2 0) : False := by
  exact h.bad 0 1 2 1 0 (by decide) (by decide) _x2 _x7 _x6 _x11
theorem c36 (_x2 : ¬ p 0 1) (_x7 : ¬ p 1 1) (_x8 : ¬ p 1 2) (_x13 : ¬ p 2 2) : False := by
  exact h.bad 0 1 2 1 2 (by decide) (by decide) _x2 _x7 _x8 _x13
theorem c38 (_x2 : ¬ p 0 1) (_x7 : ¬ p 1 1) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) : False := by
  exact h.bad 0 1 2 1 4 (by decide) (by decide) _x2 _x7 _x10 _x15
theorem c39 (_x3 : ¬ p 0 2) (_x8 : ¬ p 1 2) (_x6 : ¬ p 1 0) (_x11 : ¬ p 2 0) : False := by
  exact h.bad 0 1 2 2 0 (by decide) (by decide) _x3 _x8 _x6 _x11
theorem c41 (_x3 : ¬ p 0 2) (_x8 : ¬ p 1 2) (_x9 : ¬ p 1 3) (_x14 : ¬ p 2 3) : False := by
  exact h.bad 0 1 2 2 3 (by decide) (by decide) _x3 _x8 _x9 _x14
theorem c42 (_x3 : ¬ p 0 2) (_x8 : ¬ p 1 2) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) : False := by
  exact h.bad 0 1 2 2 4 (by decide) (by decide) _x3 _x8 _x10 _x15
theorem c43 (_x4 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x6 : ¬ p 1 0) (_x11 : ¬ p 2 0) : False := by
  exact h.bad 0 1 2 3 0 (by decide) (by decide) _x4 _x9 _x6 _x11
theorem c44 (_x4 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x7 : ¬ p 1 1) (_x12 : ¬ p 2 1) : False := by
  exact h.bad 0 1 2 3 1 (by decide) (by decide) _x4 _x9 _x7 _x12
theorem c45 (_x4 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x8 : ¬ p 1 2) (_x13 : ¬ p 2 2) : False := by
  exact h.bad 0 1 2 3 2 (by decide) (by decide) _x4 _x9 _x8 _x13
theorem c46 (_x4 : ¬ p 0 3) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x15 : ¬ p 2 4) : False := by
  exact h.bad 0 1 2 3 4 (by decide) (by decide) _x4 _x9 _x10 _x15
theorem c48 (_x5 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x7 : ¬ p 1 1) (_x12 : ¬ p 2 1) : False := by
  exact h.bad 0 1 2 4 1 (by decide) (by decide) _x5 _x10 _x7 _x12
theorem c49 (_x5 : ¬ p 0 4) (_x10 : ¬ p 1 4) (_x8 : ¬ p 1 2) (_x13 : ¬ p 2 2) : False := by
  exact h.bad 0 1 2 4 2 (by decide) (by decide) _x5 _x10 _x8 _x13
theorem c51 (_x1 : ¬ p 0 0) (_x11 : ¬ p 2 0) (_x12 : ¬ p 2 1) (_x7 : ¬ p 1 1) : False := by
  exact h.bad 0 2 1 0 1 (by decide) (by decide) _x1 _x11 _x12 _x7
theorem c52 (_x1 : ¬ p 0 0) (_x11 : ¬ p 2 0) (_x13 : ¬ p 2 2) (_x8 : ¬ p 1 2) : False := by
  exact h.bad 0 2 1 0 2 (by decide) (by decide) _x1 _x11 _x13 _x8
theorem c53 (_x1 : ¬ p 0 0) (_x11 : ¬ p 2 0) (_x14 : ¬ p 2 3) (_x9 : ¬ p 1 3) : False := by
  exact h.bad 0 2 1 0 3 (by decide) (by decide) _x1 _x11 _x14 _x9
theorem c54 (_x1 : ¬ p 0 0) (_x11 : ¬ p 2 0) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) : False := by
  exact h.bad 0 2 1 0 4 (by decide) (by decide) _x1 _x11 _x15 _x10
theorem c55 (_x2 : ¬ p 0 1) (_x12 : ¬ p 2 1) (_x11 : ¬ p 2 0) (_x6 : ¬ p 1 0) : False := by
  exact h.bad 0 2 1 1 0 (by decide) (by decide) _x2 _x12 _x11 _x6
theorem c56 (_x2 : ¬ p 0 1) (_x12 : ¬ p 2 1) (_x13 : ¬ p 2 2) (_x8 : ¬ p 1 2) : False := by
  exact h.bad 0 2 1 1 2 (by decide) (by decide) _x2 _x12 _x13 _x8
theorem c57 (_x2 : ¬ p 0 1) (_x12 : ¬ p 2 1) (_x14 : ¬ p 2 3) (_x9 : ¬ p 1 3) : False := by
  exact h.bad 0 2 1 1 3 (by decide) (by decide) _x2 _x12 _x14 _x9
theorem c58 (_x2 : ¬ p 0 1) (_x12 : ¬ p 2 1) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) : False := by
  exact h.bad 0 2 1 1 4 (by decide) (by decide) _x2 _x12 _x15 _x10
theorem c59 (_x3 : ¬ p 0 2) (_x13 : ¬ p 2 2) (_x11 : ¬ p 2 0) (_x6 : ¬ p 1 0) : False := by
  exact h.bad 0 2 1 2 0 (by decide) (by decide) _x3 _x13 _x11 _x6
theorem c60 (_x3 : ¬ p 0 2) (_x13 : ¬ p 2 2) (_x12 : ¬ p 2 1) (_x7 : ¬ p 1 1) : False := by
  exact h.bad 0 2 1 2 1 (by decide) (by decide) _x3 _x13 _x12 _x7
theorem c61 (_x3 : ¬ p 0 2) (_x13 : ¬ p 2 2) (_x14 : ¬ p 2 3) (_x9 : ¬ p 1 3) : False := by
  exact h.bad 0 2 1 2 3 (by decide) (by decide) _x3 _x13 _x14 _x9
theorem c62 (_x3 : ¬ p 0 2) (_x13 : ¬ p 2 2) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) : False := by
  exact h.bad 0 2 1 2 4 (by decide) (by decide) _x3 _x13 _x15 _x10
theorem c63 (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 3) (_x11 : ¬ p 2 0) (_x6 : ¬ p 1 0) : False := by
  exact h.bad 0 2 1 3 0 (by decide) (by decide) _x4 _x14 _x11 _x6
theorem c64 (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 3) (_x12 : ¬ p 2 1) (_x7 : ¬ p 1 1) : False := by
  exact h.bad 0 2 1 3 1 (by decide) (by decide) _x4 _x14 _x12 _x7
theorem c65 (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 3) (_x13 : ¬ p 2 2) (_x8 : ¬ p 1 2) : False := by
  exact h.bad 0 2 1 3 2 (by decide) (by decide) _x4 _x14 _x13 _x8
theorem c66 (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 3) (_x15 : ¬ p 2 4) (_x10 : ¬ p 1 4) : False := by
  exact h.bad 0 2 1 3 4 (by decide) (by decide) _x4 _x14 _x15 _x10
theorem c67 (_x5 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x11 : ¬ p 2 0) (_x6 : ¬ p 1 0) : False := by
  exact h.bad 0 2 1 4 0 (by decide) (by decide) _x5 _x15 _x11 _x6
theorem c68 (_x5 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x12 : ¬ p 2 1) (_x7 : ¬ p 1 1) : False := by
  exact h.bad 0 2 1 4 1 (by decide) (by decide) _x5 _x15 _x12 _x7
theorem c69 (_x5 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x13 : ¬ p 2 2) (_x8 : ¬ p 1 2) : False := by
  exact h.bad 0 2 1 4 2 (by decide) (by decide) _x5 _x15 _x13 _x8
theorem c70 (_x5 : ¬ p 0 4) (_x15 : ¬ p 2 4) (_x14 : ¬ p 2 3) (_x9 : ¬ p 1 3) : False := by
  exact h.bad 0 2 1 4 3 (by decide) (by decide) _x5 _x15 _x14 _x9
theorem c71 (_x6 : ¬ p 1 0) (_x1 : ¬ p 0 0) (_x2 : ¬ p 0 1) (_x12 : ¬ p 2 1) : False := by
  exact h.bad 1 0 2 0 1 (by decide) (by decide) _x6 _x1 _x2 _x12
theorem c72 (_x6 : ¬ p 1 0) (_x1 : ¬ p 0 0) (_x3 : ¬ p 0 2) (_x13 : ¬ p 2 2) : False := by
  exact h.bad 1 0 2 0 2 (by decide) (by decide) _x6 _x1 _x3 _x13
theorem c73 (_x6 : ¬ p 1 0) (_x1 : ¬ p 0 0) (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 3) : False := by
  exact h.bad 1 0 2 0 3 (by decide) (by decide) _x6 _x1 _x4 _x14
theorem c74 (_x6 : ¬ p 1 0) (_x1 : ¬ p 0 0) (_x5 : ¬ p 0 4) (_x15 : ¬ p 2 4) : False := by
  exact h.bad 1 0 2 0 4 (by decide) (by decide) _x6 _x1 _x5 _x15
theorem c75 (_x7 : ¬ p 1 1) (_x2 : ¬ p 0 1) (_x1 : ¬ p 0 0) (_x11 : ¬ p 2 0) : False := by
  exact h.bad 1 0 2 1 0 (by decide) (by decide) _x7 _x2 _x1 _x11
theorem c76 (_x7 : ¬ p 1 1) (_x2 : ¬ p 0 1) (_x3 : ¬ p 0 2) (_x13 : ¬ p 2 2) : False := by
  exact h.bad 1 0 2 1 2 (by decide) (by decide) _x7 _x2 _x3 _x13
theorem c77 (_x7 : ¬ p 1 1) (_x2 : ¬ p 0 1) (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 3) : False := by
  exact h.bad 1 0 2 1 3 (by decide) (by decide) _x7 _x2 _x4 _x14
theorem c78 (_x7 : ¬ p 1 1) (_x2 : ¬ p 0 1) (_x5 : ¬ p 0 4) (_x15 : ¬ p 2 4) : False := by
  exact h.bad 1 0 2 1 4 (by decide) (by decide) _x7 _x2 _x5 _x15
theorem c79 (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 2) (_x1 : ¬ p 0 0) (_x11 : ¬ p 2 0) : False := by
  exact h.bad 1 0 2 2 0 (by decide) (by decide) _x8 _x3 _x1 _x11
theorem c80 (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 2) (_x2 : ¬ p 0 1) (_x12 : ¬ p 2 1) : False := by
  exact h.bad 1 0 2 2 1 (by decide) (by decide) _x8 _x3 _x2 _x12
theorem c81 (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 2) (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 3) : False := by
  exact h.bad 1 0 2 2 3 (by decide) (by decide) _x8 _x3 _x4 _x14
theorem c82 (_x8 : ¬ p 1 2) (_x3 : ¬ p 0 2) (_x5 : ¬ p 0 4) (_x15 : ¬ p 2 4) : False := by
  exact h.bad 1 0 2 2 4 (by decide) (by decide) _x8 _x3 _x5 _x15
theorem c83 (_x9 : ¬ p 1 3) (_x4 : ¬ p 0 3) (_x1 : ¬ p 0 0) (_x11 : ¬ p 2 0) : False := by
  exact h.bad 1 0 2 3 0 (by decide) (by decide) _x9 _x4 _x1 _x11
theorem c84 (_x9 : ¬ p 1 3) (_x4 : ¬ p 0 3) (_x2 : ¬ p 0 1) (_x12 : ¬ p 2 1) : False := by
  exact h.bad 1 0 2 3 1 (by decide) (by decide) _x9 _x4 _x2 _x12
theorem c85 (_x9 : ¬ p 1 3) (_x4 : ¬ p 0 3) (_x3 : ¬ p 0 2) (_x13 : ¬ p 2 2) : False := by
  exact h.bad 1 0 2 3 2 (by decide) (by decide) _x9 _x4 _x3 _x13
theorem c86 (_x9 : ¬ p 1 3) (_x4 : ¬ p 0 3) (_x5 : ¬ p 0 4) (_x15 : ¬ p 2 4) : False := by
  exact h.bad 1 0 2 3 4 (by decide) (by decide) _x9 _x4 _x5 _x15
theorem c87 (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 4) (_x1 : ¬ p 0 0) (_x11 : ¬ p 2 0) : False := by
  exact h.bad 1 0 2 4 0 (by decide) (by decide) _x10 _x5 _x1 _x11
theorem c89 (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 4) (_x3 : ¬ p 0 2) (_x13 : ¬ p 2 2) : False := by
  exact h.bad 1 0 2 4 2 (by decide) (by decide) _x10 _x5 _x3 _x13
theorem c90 (_x10 : ¬ p 1 4) (_x5 : ¬ p 0 4) (_x4 : ¬ p 0 3) (_x14 : ¬ p 2 3) : False := by
  exact h.bad 1 0 2 4 3 (by decide) (by decide) _x10 _x5 _x4 _x14
theorem c91 (_x9 : p 1 3) (_x10 : p 1 4) (_x13 : ¬ p 2 2) (_x12 : ¬ p 2 1) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 1 0 := fun t => c16 h t _x9 _x10
  have h1 : ¬ p 1 1 := fun t => c19 h t _x9 _x10
  have h2 : p 0 2 := Classical.byContradiction (fun t => c59 h t _x13 _x11 h0)
  have h3 : p 0 1 := Classical.byContradiction (fun t => c55 h t _x12 _x11 h0)
  have h4 : p 0 0 := Classical.byContradiction (fun t => c31 h t h0 h1 _x12)
  exact c1 h h4 h3 h2
theorem c92 (_x7 : ¬ p 1 1) (_x9 : ¬ p 1 3) (_x13 : ¬ p 2 2) (_x12 : ¬ p 2 1) (_x11 : ¬ p 2 0) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c60 h t _x13 _x12 _x7)
  have h1 : p 0 0 := Classical.byContradiction (fun t => c51 h t _x11 _x12 _x7)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c44 h t _x9 _x7 _x12)
  exact c4 h h1 h0 h2
theorem c93 (_x10 : p 1 4) (_x11 : ¬ p 2 0) (_x13 : ¬ p 2 2) (_x12 : ¬ p 2 1) : False := by
  have h0 : ¬ p 1 3 := fun t => c91 h t _x10 _x13 _x12 _x11
  have h1 : p 1 1 := Classical.byContradiction (fun t => c92 h t h0 _x13 _x12 _x11)
  have h2 : ¬ p 1 0 := fun t => c13 h t h1 _x10
  have h3 : ¬ p 1 2 := fun t => c18 h h1 t _x10
  have h4 : p 0 2 := Classical.byContradiction (fun t => c59 h t _x13 _x11 h2)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c43 h t h0 h2 _x11)
  have h6 : p 0 0 := Classical.byContradiction (fun t => c32 h t h2 h3 _x13)
  exact c4 h h6 h4 h5
theorem c94 (_x1 : p 0 0) (_x3 : p 0 2) (_x9 : ¬ p 1 3) (_x12 : ¬ p 2 1) : False := by
  have h0 : ¬ p 0 3 := fun t => c4 h _x1 _x3 t
  have h1 : ¬ p 0 1 := fun t => c1 h _x1 t _x3
  exact c84 h _x9 h0 h1 _x12
theorem c95 (_x3 : p 0 2) (_x9 : ¬ p 1 3) (_x10 : ¬ p 1 4) (_x12 : ¬ p 2 1) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 0 := fun t => c94 h t _x3 _x9 _x12
  have h1 : p 0 4 := Classical.byContradiction (fun t => c87 h _x10 t h0 _x11)
  have h2 : p 0 3 := Classical.byContradiction (fun t => c83 h _x9 t h0 _x11)
  exact c10 h _x3 h2 h1
theorem c96 (_x9 : ¬ p 1 3) (_x13 : ¬ p 2 2) (_x12 : ¬ p 2 1) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 1 4 := fun t => c93 h t _x11 _x13 _x12
  have h1 : p 1 1 := Classical.byContradiction (fun t => c92 h t _x9 _x13 _x12 _x11)
  have h2 : ¬ p 0 2 := fun t => c95 h t _x9 h0 _x12 _x11
  have h3 : p 1 0 := Classical.byContradiction (fun t => c59 h h2 _x13 _x11 t)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c85 h _x9 t h2 _x13)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c89 h h0 t h2 _x13)
  have h6 : ¬ p 1 2 := fun t => c11 h h3 h1 t
  have h7 : ¬ p 0 0 := fun t => c6 h t h4 h5
  exact c79 h h6 h2 h7 _x11
theorem c97 (_x3 : ¬ p 0 2) (_x13 : ¬ p 2 2) (_x12 : ¬ p 2 1) (_x11 : ¬ p 2 0) : False := by
  have h0 : p 1 3 := Classical.byContradiction (fun t => c96 h t _x13 _x12 _x11)
  have h1 : p 1 0 := Classical.byContradiction (fun t => c59 h _x3 _x13 _x11 t)
  have h2 : p 1 1 := Classical.byContradiction (fun t => c60 h _x3 _x13 _x12 t)
  exact c12 h h1 h2 h0
theorem c98 (_x7 : p 1 1) (_x13 : ¬ p 2 2) (_x12 : ¬ p 2 1) (_x11 : ¬ p 2 0) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c97 h t _x13 _x12 _x11)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c96 h t _x13 _x12 _x11)
  have h2 : ¬ p 1 0 := fun t => c12 h t _x7 h1
  have h3 : ¬ p 1 2 := fun t => c17 h _x7 t h1
  have h4 : p 0 1 := Classical.byContradiction (fun t => c55 h t _x12 _x11 h2)
  have h5 : p 0 0 := Classical.byContradiction (fun t => c32 h t h2 h3 _x13)
  exact c1 h h5 h4 h0
theorem c99 (_x11 : ¬ p 2 0) (_x12 : ¬ p 2 1) (_x13 : ¬ p 2 2) : False := by
  have h0 : ¬ p 1 4 := fun t => c93 h t _x11 _x13 _x12
  have h1 : p 0 2 := Classical.byContradiction (fun t => c97 h t _x13 _x12 _x11)
  have h2 : ¬ p 1 1 := fun t => c98 h t _x13 _x12 _x11
  have h3 : p 0 0 := Classical.byContradiction (fun t => c51 h t _x11 _x12 h2)
  have h4 : p 0 4 := Classical.byContradiction (fun t => c48 h t h0 h2 _x12)
  exact c5 h h3 h1 h4
theorem c100 (_x14 : p 2 3) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 2 0 := fun t => c26 h t _x14 _x15
  have h1 : ¬ p 2 1 := fun t => c29 h t _x14 _x15
  have h2 : ¬ p 2 2 := fun t => c30 h t _x14 _x15
  exact c99 h h0 h1 h2
theorem c101 (_x7 : ¬ p 1 1) (_x3 : p 0 2) (_x13 : ¬ p 2 2) (_x12 : ¬ p 2 1) (_x14 : ¬ p 2 3) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c64 h t _x14 _x12 _x7)
  have h1 : ¬ p 0 4 := fun t => c10 h _x3 h0 t
  have h2 : ¬ p 0 0 := fun t => c4 h t _x3 h0
  have h3 : ¬ p 0 1 := fun t => c7 h t _x3 h0
  have h4 : p 1 4 := Classical.byContradiction (fun t => c48 h h1 t _x7 _x12)
  have h5 : p 1 0 := Classical.byContradiction (fun t => c31 h h2 t _x7 _x12)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c56 h h3 _x12 _x13 t)
  exact c15 h h5 h6 h4
theorem c102 (_x10 : p 1 4) (_x1 : ¬ p 0 0) (_x7 : p 1 1) (_x14 : ¬ p 2 3) : False := by
  have h0 : ¬ p 1 0 := fun t => c13 h t _x7 _x10
  have h1 : ¬ p 1 3 := fun t => c19 h _x7 t _x10
  exact c33 h _x1 h0 h1 _x14
theorem c103 (_x6 : ¬ p 1 0) (_x1 : ¬ p 0 0) (_x3 : p 0 2) (_x12 : ¬ p 2 1) (_x14 : ¬ p 2 3) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c73 h _x6 _x1 t _x14)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c71 h _x6 _x1 t _x12)
  exact c7 h h1 _x3 h0
theorem c104 (_x1 : ¬ p 0 0) (_x3 : p 0 2) (_x13 : ¬ p 2 2) (_x12 : ¬ p 2 1) (_x14 : ¬ p 2 3) : False := by
  have h0 : p 1 1 := Classical.byContradiction (fun t => c101 h t _x3 _x13 _x12 _x14)
  have h1 : ¬ p 1 4 := fun t => c102 h t _x1 h0 _x14
  have h2 : p 1 0 := Classical.byContradiction (fun t => c103 h t _x1 _x3 _x12 _x14)
  have h3 : ¬ p 1 2 := fun t => c11 h h2 h0 t
  have h4 : p 0 3 := Classical.byContradiction (fun t => c65 h t _x14 _x13 h3)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c49 h t h1 h3 _x13)
  exact c10 h _x3 h4 h5
theorem c105 (_x3 : p 0 2) (_x13 : ¬ p 2 2) (_x14 : ¬ p 2 3) (_x12 : ¬ p 2 1) : False := by
  have h0 : p 1 1 := Classical.byContradiction (fun t => c101 h t _x3 _x13 _x12 _x14)
  have h1 : p 0 0 := Classical.byContradiction (fun t => c104 h t _x3 _x13 _x12 _x14)
  have h2 : ¬ p 0 3 := fun t => c4 h h1 _x3 t
  have h3 : ¬ p 0 4 := fun t => c5 h h1 _x3 t
  have h4 : p 1 3 := Classical.byContradiction (fun t => c94 h h1 _x3 t _x12)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c90 h t h3 h2 _x14)
  exact c19 h h0 h4 h5
theorem c106 (_x13 : ¬ p 2 2) (_x12 : ¬ p 2 1) (_x14 : ¬ p 2 3) : False := by
  have h0 : ¬ p 0 2 := fun t => c105 h t _x13 _x14 _x12
  have h1 : p 1 1 := Classical.byContradiction (fun t => c60 h h0 _x13 _x12 t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c61 h h0 _x13 _x14 t)
  have h3 : ¬ p 1 4 := fun t => c19 h h1 h2 t
  have h4 : ¬ p 1 0 := fun t => c12 h t h1 h2
  have h5 : ¬ p 1 2 := fun t => c17 h h1 t h2
  have h6 : p 0 4 := Classical.byContradiction (fun t => c89 h h3 t h0 _x13)
  have h7 : p 0 0 := Classical.byContradiction (fun t => c72 h h4 t h0 _x13)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c80 h h5 h0 t _x12)
  exact c3 h h7 h8 h6
theorem c107 (_x2 : ¬ p 0 1) (_x7 : p 1 1) (_x3 : ¬ p 0 2) (_x11 : ¬ p 2 0) (_x12 : ¬ p 2 1) : False := by
  have h0 : p 1 0 := Classical.byContradiction (fun t => c55 h _x2 _x12 _x11 t)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c80 h t _x3 _x2 _x12)
  exact c11 h h0 _x7 h1
theorem c108 (_x7 : p 1 1) (_x1 : p 0 0) (_x3 : ¬ p 0 2) (_x11 : ¬ p 2 0) (_x12 : ¬ p 2 1) (_x14 : ¬ p 2 3) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c107 h t _x7 _x3 _x11 _x12)
  have h1 : ¬ p 0 3 := fun t => c2 h _x1 h0 t
  have h2 : ¬ p 0 4 := fun t => c3 h _x1 h0 t
  have h3 : p 1 0 := Classical.byContradiction (fun t => c63 h h1 _x14 _x11 t)
  have h4 : p 1 4 := Classical.byContradiction (fun t => c90 h t h2 h1 _x14)
  exact c13 h h3 _x7 h4
theorem c109 (_x1 : p 0 0) (_x3 : ¬ p 0 2) (_x14 : ¬ p 2 3) (_x11 : ¬ p 2 0) (_x12 : ¬ p 2 1) : False := by
  have h0 : ¬ p 1 1 := fun t => c108 h t _x1 _x3 _x11 _x12 _x14
  have h1 : p 0 3 := Classical.byContradiction (fun t => c64 h t _x14 _x12 h0)
  have h2 : ¬ p 0 4 := fun t => c6 h _x1 h1 t
  have h3 : ¬ p 0 1 := fun t => c2 h _x1 t h1
  have h4 : p 1 4 := Classical.byContradiction (fun t => c48 h h2 t h0 _x12)
  have h5 : p 1 0 := Classical.byContradiction (fun t => c55 h h3 _x12 _x11 t)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c57 h h3 _x12 _x14 t)
  exact c16 h h5 h6 h4
theorem c110 (_x3 : ¬ p 0 2) (_x12 : ¬ p 2 1) (_x14 : ¬ p 2 3) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 0 := fun t => c109 h t _x3 _x14 _x11 _x12
  have h1 : p 1 3 := Classical.byContradiction (fun t => c53 h h0 _x11 _x14 t)
  have h2 : p 1 1 := Classical.byContradiction (fun t => c51 h h0 _x11 _x12 t)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c79 h t _x3 h0 _x11)
  exact c17 h h2 h3 h1
theorem c111 (_x1 : ¬ p 0 0) (_x11 : ¬ p 2 0) (_x12 : ¬ p 2 1) (_x14 : ¬ p 2 3) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c110 h t _x12 _x14 _x11)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c53 h _x1 _x11 _x14 t)
  have h2 : p 1 1 := Classical.byContradiction (fun t => c51 h _x1 _x11 _x12 t)
  have h3 : p 1 0 := Classical.byContradiction (fun t => c103 h t _x1 h0 _x12 _x14)
  exact c12 h h3 h2 h1
theorem c112 (_x12 : ¬ p 2 1) (_x11 : ¬ p 2 0) (_x14 : ¬ p 2 3) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c110 h t _x12 _x14 _x11)
  have h1 : p 0 0 := Classical.byContradiction (fun t => c111 h t _x11 _x12 _x14)
  have h2 : ¬ p 0 3 := fun t => c4 h h1 h0 t
  have h3 : ¬ p 0 4 := fun t => c5 h h1 h0 t
  have h4 : p 1 3 := Classical.byContradiction (fun t => c94 h h1 h0 t _x12)
  have h5 : p 1 1 := Classical.byContradiction (fun t => c64 h h2 _x14 _x12 t)
  have h6 : p 1 4 := Classical.byContradiction (fun t => c90 h t h3 h2 _x14)
  exact c19 h h5 h4 h6
theorem c113 (_x12 : ¬ p 2 1) (_x15 : p 2 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c100 h t _x15
  have h1 : p 2 2 := Classical.byContradiction (fun t => c106 h t _x12 h0)
  have h2 : ¬ p 2 0 := fun t => c25 h t h1 _x15
  exact c112 h _x12 h2 h0
theorem c114 (_x1 : p 0 0) (_x3 : p 0 2) (_x15 : p 2 4) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c113 h t _x15)
  have h1 : ¬ p 2 0 := fun t => c23 h t h0 _x15
  have h2 : ¬ p 2 3 := fun t => c100 h t _x15
  have h3 : ¬ p 0 3 := fun t => c4 h _x1 _x3 t
  have h4 : ¬ p 0 4 := fun t => c5 h _x1 _x3 t
  have h5 : ¬ p 0 1 := fun t => c1 h _x1 t _x3
  have h6 : p 1 0 := Classical.byContradiction (fun t => c63 h h3 h2 h1 t)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c90 h t h4 h3 h2)
  have h8 : p 1 1 := Classical.byContradiction (fun t => c77 h t h5 h3 h2)
  exact c13 h h6 h8 h7
theorem c115 (_x3 : p 0 2) (_x15 : p 2 4) : False := by
  have h0 : p 2 1 := Classical.byContradiction (fun t => c113 h t _x15)
  have h1 : ¬ p 2 2 := fun t => c28 h h0 t _x15
  have h2 : ¬ p 2 0 := fun t => c23 h t h0 _x15
  have h3 : ¬ p 2 3 := fun t => c100 h t _x15
  have h4 : ¬ p 0 0 := fun t => c114 h t _x3 _x15
  have h5 : p 1 3 := Classical.byContradiction (fun t => c53 h h4 h2 h3 t)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c52 h h4 h2 h1 t)
  have h7 : ¬ p 1 4 := fun t => c20 h h6 h5 t
  have h8 : ¬ p 1 0 := fun t => c14 h t h6 h5
  have h9 : ¬ p 1 1 := fun t => c17 h t h6 h5
  have h10 : p 0 4 := Classical.byContradiction (fun t => c87 h h7 t h4 h2)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c35 h t h9 h8 h2)
  exact c8 h h11 _x3 h10
theorem c116 (_x15 : p 2 4) : False := by
  have h0 : ¬ p 2 3 := fun t => c100 h t _x15
  have h1 : p 2 1 := Classical.byContradiction (fun t => c113 h t _x15)
  have h2 : ¬ p 2 0 := fun t => c23 h t h1 _x15
  have h3 : ¬ p 2 2 := fun t => c28 h h1 t _x15
  have h4 : ¬ p 0 2 := fun t => c115 h t _x15
  have h5 : p 1 0 := Classical.byContradiction (fun t => c59 h h4 h3 h2 t)
  have h6 : p 1 3 := Classical.byContradiction (fun t => c61 h h4 h3 h0 t)
  have h7 : ¬ p 1 4 := fun t => c16 h h5 h6 t
  have h8 : ¬ p 1 1 := fun t => c12 h h5 t h6
  have h9 : ¬ p 1 2 := fun t => c14 h h5 t h6
  have h10 : p 0 4 := Classical.byContradiction (fun t => c89 h h7 t h4 h3)
  have h11 : p 0 1 := Classical.byContradiction (fun t => c76 h h8 t h4 h3)
  have h12 : p 0 0 := Classical.byContradiction (fun t => c79 h h9 h4 t h2)
  exact c3 h h12 h11 h10
theorem c117 (_x5 : p 0 4) (_x7 : ¬ p 1 1) (_x1 : p 0 0) (_x14 : ¬ p 2 3) : False := by
  have h0 : ¬ p 0 1 := fun t => c3 h _x1 t _x5
  have h1 : ¬ p 0 3 := fun t => c6 h _x1 t _x5
  exact c77 h _x7 h0 h1 _x14
theorem c118 (_x5 : ¬ p 0 4) (_x3 : ¬ p 0 2) (_x14 : ¬ p 2 3) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : p 1 0 := Classical.byContradiction (fun t => c67 h _x5 h0 _x11 t)
  have h2 : p 1 3 := Classical.byContradiction (fun t => c70 h _x5 h0 _x14 t)
  have h3 : p 1 2 := Classical.byContradiction (fun t => c82 h t _x3 _x5 h0)
  exact c14 h h1 h3 h2
theorem c119 (_x1 : p 0 0) (_x5 : p 0 4) (_x14 : ¬ p 2 3) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : ¬ p 0 3 := fun t => c6 h _x1 t _x5
  have h2 : p 1 1 := Classical.byContradiction (fun t => c117 h _x5 t _x1 _x14)
  have h3 : p 1 4 := Classical.byContradiction (fun t => c66 h h1 _x14 h0 t)
  have h4 : p 1 0 := Classical.byContradiction (fun t => c63 h h1 _x14 _x11 t)
  exact c13 h h4 h2 h3
theorem c120 (_x3 : ¬ p 0 2) (_x14 : ¬ p 2 3) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c118 h t _x3 _x14 _x11)
  have h2 : ¬ p 0 0 := fun t => c119 h t h1 _x14 _x11
  have h3 : p 1 4 := Classical.byContradiction (fun t => c54 h h2 _x11 h0 t)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c53 h h2 _x11 _x14 t)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c79 h t _x3 h2 _x11)
  exact c20 h h5 h4 h3
theorem c121 (_x1 : ¬ p 0 0) (_x14 : ¬ p 2 3) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c120 h t _x14 _x11)
  have h2 : p 1 4 := Classical.byContradiction (fun t => c54 h _x1 _x11 h0 t)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c53 h _x1 _x11 _x14 t)
  have h4 : ¬ p 1 1 := fun t => c102 h h2 _x1 t _x14
  have h5 : ¬ p 1 0 := fun t => c16 h t h3 h2
  have h6 : p 0 1 := Classical.byContradiction (fun t => c75 h h4 t _x1 _x11)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c63 h t _x14 _x11 h5)
  exact c7 h h6 h1 h7
theorem c122 (_x14 : ¬ p 2 3) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : p 0 2 := Classical.byContradiction (fun t => c120 h t _x14 _x11)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c121 h t _x14 _x11)
  have h3 : ¬ p 0 3 := fun t => c4 h h2 h1 t
  have h4 : ¬ p 0 4 := fun t => c5 h h2 h1 t
  have h5 : p 1 4 := Classical.byContradiction (fun t => c66 h h3 _x14 h0 t)
  have h6 : p 1 0 := Classical.byContradiction (fun t => c63 h h3 _x14 _x11 t)
  have h7 : p 1 3 := Classical.byContradiction (fun t => c86 h t h3 h4 h0)
  exact c16 h h6 h7 h5
theorem c123 (_x3 : p 0 2) (_x1 : p 0 0) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : ¬ p 0 3 := fun t => c4 h _x1 _x3 t
  have h2 : ¬ p 0 4 := fun t => c5 h _x1 _x3 t
  have h3 : ¬ p 0 1 := fun t => c1 h _x1 t _x3
  have h4 : p 1 3 := Classical.byContradiction (fun t => c86 h t h1 h2 h0)
  have h5 : p 1 0 := Classical.byContradiction (fun t => c67 h h2 h0 _x11 t)
  have h6 : p 1 1 := Classical.byContradiction (fun t => c78 h t h3 h2 h0)
  exact c12 h h5 h6 h4
theorem c124 (_x6 : p 1 0) (_x9 : p 1 3) (_x3 : ¬ p 0 2) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : ¬ p 1 4 := fun t => c16 h _x6 _x9 t
  have h2 : ¬ p 1 2 := fun t => c14 h _x6 t _x9
  exact c42 h _x3 h2 h1 h0
theorem c125 (_x9 : p 1 3) (_x1 : p 0 0) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : ¬ p 0 2 := fun t => c123 h t _x1 _x11
  have h2 : p 2 3 := Classical.byContradiction (fun t => c122 h t _x11)
  have h3 : ¬ p 1 0 := fun t => c124 h t _x9 h1
  have h4 : p 2 2 := Classical.byContradiction (fun t => c59 h h1 t _x11 h3)
  have h5 : p 0 4 := Classical.byContradiction (fun t => c67 h t h0 _x11 h3)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c39 h h1 t h3 _x11)
  have h7 : ¬ p 2 1 := fun t => c27 h t h4 h2
  have h8 : ¬ p 0 1 := fun t => c3 h _x1 t h5
  have h9 : ¬ p 1 4 := fun t => c20 h h6 _x9 t
  exact c58 h h8 h7 h0 h9
theorem c126 (_x6 : ¬ p 1 0) (_x1 : p 0 0) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : ¬ p 1 3 := fun t => c125 h t _x1 _x11
  have h2 : p 0 4 := Classical.byContradiction (fun t => c67 h t h0 _x11 _x6)
  have h3 : p 0 3 := Classical.byContradiction (fun t => c43 h t h1 _x6 _x11)
  exact c6 h _x1 h3 h2
theorem c127 (_x5 : p 0 4) (_x9 : ¬ p 1 3) (_x3 : ¬ p 0 2) (_x1 : p 0 0) (_x14 : p 2 3) : False := by
  have h0 : ¬ p 0 1 := fun t => c3 h _x1 t _x5
  have h1 : ¬ p 0 3 := fun t => c6 h _x1 t _x5
  have h2 : p 2 2 := Classical.byContradiction (fun t => c85 h _x9 h1 _x3 t)
  have h3 : p 2 1 := Classical.byContradiction (fun t => c84 h _x9 h1 h0 t)
  exact c27 h h3 h2 _x14
theorem c128 (_x1 : p 0 0) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : p 2 3 := Classical.byContradiction (fun t => c122 h t _x11)
  have h2 : ¬ p 0 2 := fun t => c123 h t _x1 _x11
  have h3 : ¬ p 1 3 := fun t => c125 h t _x1 _x11
  have h4 : p 1 0 := Classical.byContradiction (fun t => c126 h t _x1 _x11)
  have h5 : ¬ p 0 4 := fun t => c127 h t h3 h2 _x1 h1
  have h6 : p 1 2 := Classical.byContradiction (fun t => c82 h t h2 h5 h0)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c86 h h3 t h5 h0)
  have h8 : ¬ p 1 1 := fun t => c11 h h4 t h6
  have h9 : ¬ p 0 1 := fun t => c2 h _x1 t h7
  exact c78 h h8 h9 h5 h0
theorem c129 (_x6 : p 1 0) (_x4 : p 0 3) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : ¬ p 0 0 := fun t => c128 h t _x11
  have h2 : p 1 4 := Classical.byContradiction (fun t => c54 h h1 _x11 h0 t)
  have h3 : ¬ p 1 2 := fun t => c15 h _x6 t h2
  have h4 : ¬ p 1 1 := fun t => c13 h _x6 t h2
  have h5 : p 0 2 := Classical.byContradiction (fun t => c79 h h3 t h1 _x11)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c75 h h4 t h1 _x11)
  exact c7 h h6 h5 _x4
theorem c130 (_x4 : p 0 3) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : ¬ p 0 0 := fun t => c128 h t _x11
  have h2 : p 1 4 := Classical.byContradiction (fun t => c54 h h1 _x11 h0 t)
  have h3 : ¬ p 1 0 := fun t => c129 h t _x4 _x11
  have h4 : p 0 4 := Classical.byContradiction (fun t => c74 h h3 h1 t h0)
  have h5 : ¬ p 0 2 := fun t => c10 h t _x4 h4
  have h6 : ¬ p 0 1 := fun t => c9 h t _x4 h4
  have h7 : p 1 2 := Classical.byContradiction (fun t => c79 h t h5 h1 _x11)
  have h8 : p 1 1 := Classical.byContradiction (fun t => c75 h t h6 h1 _x11)
  exact c18 h h8 h7 h2
theorem c131 (_x1 : ¬ p 0 0) (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : p 1 4 := Classical.byContradiction (fun t => c54 h _x1 _x11 h0 t)
  have h2 : ¬ p 0 3 := fun t => c130 h t _x11
  have h3 : p 1 3 := Classical.byContradiction (fun t => c83 h t h2 _x1 _x11)
  have h4 : ¬ p 1 0 := fun t => c16 h t h3 h1
  have h5 : ¬ p 1 2 := fun t => c20 h t h3 h1
  have h6 : ¬ p 1 1 := fun t => c19 h t h3 h1
  have h7 : p 0 4 := Classical.byContradiction (fun t => c74 h h4 _x1 t h0)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c39 h t h5 h4 _x11)
  have h9 : p 0 1 := Classical.byContradiction (fun t => c75 h h6 t _x1 _x11)
  exact c8 h h9 h8 h7
theorem c132 (_x11 : ¬ p 2 0) : False := by
  have h0 : ¬ p 0 0 := fun t => c128 h t _x11
  exact c131 h h0 _x11
theorem c133 (_x6 : ¬ p 1 0) (_x2 : ¬ p 0 1) (_x4 : ¬ p 0 3) (_x1 : ¬ p 0 0) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c132 h t)
  have h1 : p 2 3 := Classical.byContradiction (fun t => c73 h _x6 _x1 _x4 t)
  have h2 : p 2 1 := Classical.byContradiction (fun t => c71 h _x6 _x1 _x2 t)
  exact c22 h h0 h2 h1
theorem c134 (_x2 : ¬ p 0 1) (_x4 : ¬ p 0 3) (_x9 : p 1 3) (_x1 : ¬ p 0 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : p 1 0 := Classical.byContradiction (fun t => c133 h t _x2 _x4 _x1)
  have h2 : ¬ p 1 4 := fun t => c16 h h1 _x9 t
  have h3 : ¬ p 1 1 := fun t => c12 h h1 t _x9
  exact c38 h _x2 h3 h2 h0
theorem c135 (_x4 : ¬ p 0 3) (_x5 : p 0 4) (_x9 : p 1 3) (_x1 : ¬ p 0 0) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c132 h t)
  have h1 : p 0 1 := Classical.byContradiction (fun t => c134 h t _x4 _x9 _x1)
  have h2 : ¬ p 0 2 := fun t => c8 h h1 t _x5
  have h3 : ¬ p 1 0 := fun t => c124 h t _x9 h2
  have h4 : p 2 3 := Classical.byContradiction (fun t => c73 h h3 _x1 _x4 t)
  have h5 : p 2 2 := Classical.byContradiction (fun t => c72 h h3 _x1 h2 t)
  exact c24 h h0 h5 h4
theorem c136 (_x5 : p 0 4) (_x9 : p 1 3) (_x1 : ¬ p 0 0) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c132 h t)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c135 h t _x5 _x9 _x1)
  have h2 : ¬ p 0 2 := fun t => c10 h t h1 _x5
  have h3 : ¬ p 0 1 := fun t => c9 h t h1 _x5
  have h4 : ¬ p 1 0 := fun t => c124 h t _x9 h2
  have h5 : p 2 1 := Classical.byContradiction (fun t => c71 h h4 _x1 h3 t)
  have h6 : p 2 2 := Classical.byContradiction (fun t => c72 h h4 _x1 h2 t)
  exact c21 h h0 h5 h6
theorem c137 (_x9 : p 1 3) (_x1 : ¬ p 0 0) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c132 h t)
  have h1 : ¬ p 2 4 := fun t => c116 h t
  have h2 : ¬ p 0 4 := fun t => c136 h t _x9 _x1
  have h3 : p 1 0 := Classical.byContradiction (fun t => c74 h t _x1 h2 h1)
  have h4 : ¬ p 1 4 := fun t => c16 h h3 _x9 t
  have h5 : ¬ p 1 1 := fun t => c12 h h3 t _x9
  have h6 : ¬ p 1 2 := fun t => c14 h h3 t _x9
  have h7 : p 2 1 := Classical.byContradiction (fun t => c48 h h2 h4 h5 t)
  have h8 : p 2 2 := Classical.byContradiction (fun t => c69 h h2 h1 t h6)
  exact c21 h h0 h7 h8
theorem c138 (_x5 : ¬ p 0 4) (_x1 : ¬ p 0 0) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c132 h t)
  have h1 : ¬ p 2 4 := fun t => c116 h t
  have h2 : ¬ p 1 3 := fun t => c137 h t _x1
  have h3 : p 2 3 := Classical.byContradiction (fun t => c70 h _x5 h1 t h2)
  have h4 : p 1 0 := Classical.byContradiction (fun t => c74 h t _x1 _x5 h1)
  have h5 : ¬ p 2 1 := fun t => c22 h h0 t h3
  have h6 : ¬ p 2 2 := fun t => c24 h h0 t h3
  have h7 : p 1 1 := Classical.byContradiction (fun t => c68 h _x5 h1 h5 t)
  have h8 : p 1 2 := Classical.byContradiction (fun t => c69 h _x5 h1 h6 t)
  exact c11 h h4 h7 h8
theorem c139 (_x10 : ¬ p 1 4) (_x13 : ¬ p 2 2) (_x1 : ¬ p 0 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : p 0 4 := Classical.byContradiction (fun t => c138 h t _x1)
  have h2 : ¬ p 1 3 := fun t => c137 h t _x1
  have h3 : p 0 2 := Classical.byContradiction (fun t => c62 h t _x13 h0 _x10)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c46 h t h2 _x10 h0)
  exact c10 h h3 h4 h1
theorem c140 (_x13 : ¬ p 2 2) (_x6 : p 1 0) (_x1 : ¬ p 0 0) : False := by
  have h0 : p 0 4 := Classical.byContradiction (fun t => c138 h t _x1)
  have h1 : ¬ p 1 3 := fun t => c137 h t _x1
  have h2 : p 1 4 := Classical.byContradiction (fun t => c139 h t _x13 _x1)
  have h3 : ¬ p 1 2 := fun t => c15 h _x6 t h2
  have h4 : ¬ p 1 1 := fun t => c13 h _x6 t h2
  have h5 : p 0 3 := Classical.byContradiction (fun t => c45 h t h1 h3 _x13)
  have h6 : p 0 1 := Classical.byContradiction (fun t => c36 h t h4 h3 _x13)
  exact c9 h h6 h5 h0
theorem c141 (_x6 : p 1 0) (_x1 : ¬ p 0 0) : False := by
  have h0 : p 2 0 := Classical.byContradiction (fun t => c132 h t)
  have h1 : p 0 4 := Classical.byContradiction (fun t => c138 h t _x1)
  have h2 : ¬ p 1 3 := fun t => c137 h t _x1
  have h3 : p 2 2 := Classical.byContradiction (fun t => c140 h t _x6 _x1)
  have h4 : ¬ p 2 3 := fun t => c24 h h0 h3 t
  have h5 : ¬ p 2 1 := fun t => c21 h h0 t h3
  have h6 : p 0 1 := Classical.byContradiction (fun t => c57 h t h5 h4 h2)
  have h7 : ¬ p 0 2 := fun t => c8 h h6 t h1
  have h8 : ¬ p 0 3 := fun t => c9 h h6 t h1
  have h9 : p 1 2 := Classical.byContradiction (fun t => c41 h h7 t h2 h4)
  have h10 : p 1 1 := Classical.byContradiction (fun t => c44 h h8 h2 t h5)
  exact c11 h _x6 h10 h9
theorem c142 (_x1 : ¬ p 0 0) : False := by
  have h0 : ¬ p 2 4 := fun t => c116 h t
  have h1 : p 2 0 := Classical.byContradiction (fun t => c132 h t)
  have h2 : ¬ p 1 3 := fun t => c137 h t _x1
  have h3 : ¬ p 1 0 := fun t => c141 h t _x1
  have h4 : p 1 4 := Classical.byContradiction (fun t => c34 h _x1 h3 t h0)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c33 h _x1 h3 h2 t)
  have h6 : ¬ p 2 1 := fun t => c22 h h1 t h5
  have h7 : ¬ p 2 2 := fun t => c24 h h1 t h5
  have h8 : p 1 1 := Classical.byContradiction (fun t => c31 h _x1 h3 t h6)
  have h9 : p 1 2 := Classical.byContradiction (fun t => c32 h _x1 h3 t h7)
  exact c18 h h8 h9 h4
theorem c143 (_x9 : ¬ p 1 3) (_x5 : p 0 4) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c142 h t)
  have h1 : p 2 0 := Classical.byContradiction (fun t => c132 h t)
  have h2 : ¬ p 0 3 := fun t => c6 h h0 t _x5
  have h3 : ¬ p 0 2 := fun t => c5 h h0 t _x5
  have h4 : ¬ p 0 1 := fun t => c3 h h0 t _x5
  have h5 : p 2 2 := Classical.byContradiction (fun t => c85 h _x9 h2 h3 t)
  have h6 : p 2 1 := Classical.byContradiction (fun t => c84 h _x9 h2 h4 t)
  exact c21 h h1 h6 h5
theorem c144 (_x14 : ¬ p 2 3) (_x5 : p 0 4) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c142 h t)
  have h1 : ¬ p 2 4 := fun t => c116 h t
  have h2 : ¬ p 0 3 := fun t => c6 h h0 t _x5
  have h3 : ¬ p 0 2 := fun t => c5 h h0 t _x5
  have h4 : p 1 1 := Classical.byContradiction (fun t => c117 h _x5 t h0 _x14)
  have h5 : p 1 4 := Classical.byContradiction (fun t => c66 h h2 _x14 h1 t)
  have h6 : p 1 2 := Classical.byContradiction (fun t => c81 h t h3 h2 _x14)
  exact c18 h h4 h6 h5
theorem c145 (_x5 : p 0 4) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c142 h t)
  have h1 : p 2 0 := Classical.byContradiction (fun t => c132 h t)
  have h2 : ¬ p 0 1 := fun t => c3 h h0 t _x5
  have h3 : ¬ p 0 2 := fun t => c5 h h0 t _x5
  have h4 : p 1 3 := Classical.byContradiction (fun t => c143 h t _x5)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c144 h t _x5)
  have h6 : ¬ p 2 1 := fun t => c22 h h1 t h5
  have h7 : ¬ p 2 2 := fun t => c24 h h1 t h5
  have h8 : p 1 2 := Classical.byContradiction (fun t => c56 h h2 h6 h7 t)
  have h9 : p 1 1 := Classical.byContradiction (fun t => c76 h t h2 h3 h7)
  exact c17 h h9 h8 h4
theorem c146 (_x4 : ¬ p 0 3) (_x8 : p 1 2) : False := by
  have h0 : ¬ p 0 4 := fun t => c145 h t
  have h1 : ¬ p 2 4 := fun t => c116 h t
  have h2 : p 2 0 := Classical.byContradiction (fun t => c132 h t)
  have h3 : p 1 3 := Classical.byContradiction (fun t => c86 h t _x4 h0 h1)
  have h4 : ¬ p 1 1 := fun t => c17 h t _x8 h3
  have h5 : ¬ p 1 4 := fun t => c20 h _x8 h3 t
  have h6 : p 2 1 := Classical.byContradiction (fun t => c68 h h0 h1 t h4)
  have h7 : p 2 3 := Classical.byContradiction (fun t => c66 h _x4 t h1 h5)
  exact c22 h h2 h6 h7
theorem c147 (_x13 : ¬ p 2 2) : False := by
  have h0 : p 0 0 := Classical.byContradiction (fun t => c142 h t)
  have h1 : ¬ p 2 4 := fun t => c116 h t
  have h2 : ¬ p 0 4 := fun t => c145 h t
  have h3 : p 1 2 := Classical.byContradiction (fun t => c69 h h2 h1 _x13 t)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c146 h t h3)
  have h5 : ¬ p 0 2 := fun t => c4 h h0 t h4
  have h6 : ¬ p 0 1 := fun t => c2 h h0 t h4
  have h7 : p 1 4 := Classical.byContradiction (fun t => c62 h h5 _x13 h1 t)
  have h8 : p 1 1 := Classical.byContradiction (fun t => c78 h t h6 h2 h1)
  exact c18 h h8 h3 h7
theorem c148 (_x14 : p 2 3) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c147 h t)
  have h1 : p 2 0 := Classical.byContradiction (fun t => c132 h t)
  exact c24 h h1 h0 _x14
theorem c149 (_x12 : p 2 1) : False := by
  have h0 : p 2 2 := Classical.byContradiction (fun t => c147 h t)
  have h1 : p 2 0 := Classical.byContradiction (fun t => c132 h t)
  exact c21 h h1 _x12 h0
theorem c150 (_x9 : ¬ p 1 3) : False := by
  have h0 : ¬ p 2 3 := fun t => c148 h t
  have h1 : ¬ p 2 4 := fun t => c116 h t
  have h2 : ¬ p 0 4 := fun t => c145 h t
  exact c70 h h2 h1 h0 _x9
theorem c151 (_x7 : ¬ p 1 1) : False := by
  have h0 : ¬ p 2 1 := fun t => c149 h t
  have h1 : ¬ p 2 4 := fun t => c116 h t
  have h2 : ¬ p 0 4 := fun t => c145 h t
  exact c68 h h2 h1 h0 _x7
theorem c152 (_x10 : p 1 4) : False := by
  have h0 : p 1 1 := Classical.byContradiction (fun t => c151 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c150 h t)
  exact c19 h h0 h1 _x10
theorem c154 (_x8 : p 1 2) : False := by
  have h0 : p 1 1 := Classical.byContradiction (fun t => c151 h t)
  have h1 : p 1 3 := Classical.byContradiction (fun t => c150 h t)
  exact c17 h h0 _x8 h1
theorem c155 (_x2 : ¬ p 0 1) : False := by
  have h0 : ¬ p 1 4 := fun t => c152 h t
  have h1 : ¬ p 2 4 := fun t => c116 h t
  have h2 : ¬ p 2 1 := fun t => c149 h t
  exact c58 h _x2 h2 h1 h0
theorem c157 (_x3 : ¬ p 0 2) : False := by
  have h0 : ¬ p 1 2 := fun t => c154 h t
  have h1 : ¬ p 0 4 := fun t => c145 h t
  have h2 : ¬ p 2 4 := fun t => c116 h t
  exact c82 h h0 _x3 h1 h2
theorem impossible  : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c155 h t)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c157 h t)
  have h2 : p 0 0 := Classical.byContradiction (fun t => c142 h t)
  exact c1 h h2 h0 h1
#print axioms impossible
end A5.Gap3
