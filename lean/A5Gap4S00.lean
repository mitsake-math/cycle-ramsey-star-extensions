import A5Gap4Defs
namespace A5.Gap4
variable {p : P} (h : Bad p)
include h
theorem c1 (_x1 : p 0 0) (_x2 : p 0 1) (_x3 : p 0 2) : False := by
  exact h.tri 0 0 1 2 (by decide) _x1 _x2 _x3
theorem c2 (_x1 : p 0 0) (_x2 : p 0 1) (_x4 : p 0 3) : False := by
  exact h.tri 0 0 1 3 (by decide) _x1 _x2 _x4
theorem c3 (_x1 : p 0 0) (_x2 : p 0 1) (_x5 : p 0 4) : False := by
  exact h.tri 0 0 1 4 (by decide) _x1 _x2 _x5
theorem c4 (_x1 : p 0 0) (_x2 : p 0 1) (_x6 : p 0 5) : False := by
  exact h.tri 0 0 1 5 (by decide) _x1 _x2 _x6
theorem c5 (_x1 : p 0 0) (_x3 : p 0 2) (_x4 : p 0 3) : False := by
  exact h.tri 0 0 2 3 (by decide) _x1 _x3 _x4
theorem c6 (_x1 : p 0 0) (_x3 : p 0 2) (_x5 : p 0 4) : False := by
  exact h.tri 0 0 2 4 (by decide) _x1 _x3 _x5
theorem c7 (_x1 : p 0 0) (_x3 : p 0 2) (_x6 : p 0 5) : False := by
  exact h.tri 0 0 2 5 (by decide) _x1 _x3 _x6
theorem c8 (_x1 : p 0 0) (_x4 : p 0 3) (_x5 : p 0 4) : False := by
  exact h.tri 0 0 3 4 (by decide) _x1 _x4 _x5
theorem c9 (_x1 : p 0 0) (_x4 : p 0 3) (_x6 : p 0 5) : False := by
  exact h.tri 0 0 3 5 (by decide) _x1 _x4 _x6
theorem c10 (_x1 : p 0 0) (_x5 : p 0 4) (_x6 : p 0 5) : False := by
  exact h.tri 0 0 4 5 (by decide) _x1 _x5 _x6
theorem c11 (_x2 : p 0 1) (_x3 : p 0 2) (_x4 : p 0 3) : False := by
  exact h.tri 0 1 2 3 (by decide) _x2 _x3 _x4
theorem c12 (_x2 : p 0 1) (_x3 : p 0 2) (_x5 : p 0 4) : False := by
  exact h.tri 0 1 2 4 (by decide) _x2 _x3 _x5
theorem c13 (_x2 : p 0 1) (_x3 : p 0 2) (_x6 : p 0 5) : False := by
  exact h.tri 0 1 2 5 (by decide) _x2 _x3 _x6
theorem c14 (_x2 : p 0 1) (_x4 : p 0 3) (_x5 : p 0 4) : False := by
  exact h.tri 0 1 3 4 (by decide) _x2 _x4 _x5
theorem c15 (_x2 : p 0 1) (_x4 : p 0 3) (_x6 : p 0 5) : False := by
  exact h.tri 0 1 3 5 (by decide) _x2 _x4 _x6
theorem c16 (_x2 : p 0 1) (_x5 : p 0 4) (_x6 : p 0 5) : False := by
  exact h.tri 0 1 4 5 (by decide) _x2 _x5 _x6
theorem c17 (_x3 : p 0 2) (_x4 : p 0 3) (_x5 : p 0 4) : False := by
  exact h.tri 0 2 3 4 (by decide) _x3 _x4 _x5
theorem c18 (_x3 : p 0 2) (_x4 : p 0 3) (_x6 : p 0 5) : False := by
  exact h.tri 0 2 3 5 (by decide) _x3 _x4 _x6
theorem c19 (_x3 : p 0 2) (_x5 : p 0 4) (_x6 : p 0 5) : False := by
  exact h.tri 0 2 4 5 (by decide) _x3 _x5 _x6
theorem c20 (_x4 : p 0 3) (_x5 : p 0 4) (_x6 : p 0 5) : False := by
  exact h.tri 0 3 4 5 (by decide) _x4 _x5 _x6
theorem c21 (_x7 : p 1 0) (_x8 : p 1 1) (_x9 : p 1 2) : False := by
  exact h.tri 1 0 1 2 (by decide) _x7 _x8 _x9
theorem c22 (_x7 : p 1 0) (_x8 : p 1 1) (_x10 : p 1 3) : False := by
  exact h.tri 1 0 1 3 (by decide) _x7 _x8 _x10
theorem c23 (_x7 : p 1 0) (_x8 : p 1 1) (_x11 : p 1 4) : False := by
  exact h.tri 1 0 1 4 (by decide) _x7 _x8 _x11
theorem c24 (_x7 : p 1 0) (_x8 : p 1 1) (_x12 : p 1 5) : False := by
  exact h.tri 1 0 1 5 (by decide) _x7 _x8 _x12
theorem c25 (_x7 : p 1 0) (_x9 : p 1 2) (_x10 : p 1 3) : False := by
  exact h.tri 1 0 2 3 (by decide) _x7 _x9 _x10
theorem c26 (_x7 : p 1 0) (_x9 : p 1 2) (_x11 : p 1 4) : False := by
  exact h.tri 1 0 2 4 (by decide) _x7 _x9 _x11
theorem c27 (_x7 : p 1 0) (_x9 : p 1 2) (_x12 : p 1 5) : False := by
  exact h.tri 1 0 2 5 (by decide) _x7 _x9 _x12
theorem c28 (_x7 : p 1 0) (_x10 : p 1 3) (_x11 : p 1 4) : False := by
  exact h.tri 1 0 3 4 (by decide) _x7 _x10 _x11
theorem c29 (_x7 : p 1 0) (_x10 : p 1 3) (_x12 : p 1 5) : False := by
  exact h.tri 1 0 3 5 (by decide) _x7 _x10 _x12
theorem c30 (_x7 : p 1 0) (_x11 : p 1 4) (_x12 : p 1 5) : False := by
  exact h.tri 1 0 4 5 (by decide) _x7 _x11 _x12
theorem c31 (_x8 : p 1 1) (_x9 : p 1 2) (_x10 : p 1 3) : False := by
  exact h.tri 1 1 2 3 (by decide) _x8 _x9 _x10
theorem c32 (_x8 : p 1 1) (_x9 : p 1 2) (_x11 : p 1 4) : False := by
  exact h.tri 1 1 2 4 (by decide) _x8 _x9 _x11
theorem c33 (_x8 : p 1 1) (_x9 : p 1 2) (_x12 : p 1 5) : False := by
  exact h.tri 1 1 2 5 (by decide) _x8 _x9 _x12
theorem c34 (_x8 : p 1 1) (_x10 : p 1 3) (_x11 : p 1 4) : False := by
  exact h.tri 1 1 3 4 (by decide) _x8 _x10 _x11
theorem c35 (_x8 : p 1 1) (_x10 : p 1 3) (_x12 : p 1 5) : False := by
  exact h.tri 1 1 3 5 (by decide) _x8 _x10 _x12
theorem c36 (_x8 : p 1 1) (_x11 : p 1 4) (_x12 : p 1 5) : False := by
  exact h.tri 1 1 4 5 (by decide) _x8 _x11 _x12
theorem c37 (_x9 : p 1 2) (_x10 : p 1 3) (_x11 : p 1 4) : False := by
  exact h.tri 1 2 3 4 (by decide) _x9 _x10 _x11
theorem c38 (_x9 : p 1 2) (_x10 : p 1 3) (_x12 : p 1 5) : False := by
  exact h.tri 1 2 3 5 (by decide) _x9 _x10 _x12
theorem c39 (_x9 : p 1 2) (_x11 : p 1 4) (_x12 : p 1 5) : False := by
  exact h.tri 1 2 4 5 (by decide) _x9 _x11 _x12
theorem c40 (_x10 : p 1 3) (_x11 : p 1 4) (_x12 : p 1 5) : False := by
  exact h.tri 1 3 4 5 (by decide) _x10 _x11 _x12
theorem c41 (_x13 : p 2 0) (_x14 : p 2 1) (_x15 : p 2 2) : False := by
  exact h.tri 2 0 1 2 (by decide) _x13 _x14 _x15
theorem c42 (_x13 : p 2 0) (_x14 : p 2 1) (_x16 : p 2 3) : False := by
  exact h.tri 2 0 1 3 (by decide) _x13 _x14 _x16
theorem c43 (_x13 : p 2 0) (_x14 : p 2 1) (_x17 : p 2 4) : False := by
  exact h.tri 2 0 1 4 (by decide) _x13 _x14 _x17
theorem c44 (_x13 : p 2 0) (_x14 : p 2 1) (_x18 : p 2 5) : False := by
  exact h.tri 2 0 1 5 (by decide) _x13 _x14 _x18
theorem c45 (_x13 : p 2 0) (_x15 : p 2 2) (_x16 : p 2 3) : False := by
  exact h.tri 2 0 2 3 (by decide) _x13 _x15 _x16
theorem c46 (_x13 : p 2 0) (_x15 : p 2 2) (_x17 : p 2 4) : False := by
  exact h.tri 2 0 2 4 (by decide) _x13 _x15 _x17
theorem c47 (_x13 : p 2 0) (_x15 : p 2 2) (_x18 : p 2 5) : False := by
  exact h.tri 2 0 2 5 (by decide) _x13 _x15 _x18
theorem c48 (_x13 : p 2 0) (_x16 : p 2 3) (_x17 : p 2 4) : False := by
  exact h.tri 2 0 3 4 (by decide) _x13 _x16 _x17
theorem c49 (_x13 : p 2 0) (_x16 : p 2 3) (_x18 : p 2 5) : False := by
  exact h.tri 2 0 3 5 (by decide) _x13 _x16 _x18
theorem c50 (_x13 : p 2 0) (_x17 : p 2 4) (_x18 : p 2 5) : False := by
  exact h.tri 2 0 4 5 (by decide) _x13 _x17 _x18
theorem c51 (_x14 : p 2 1) (_x15 : p 2 2) (_x16 : p 2 3) : False := by
  exact h.tri 2 1 2 3 (by decide) _x14 _x15 _x16
theorem c52 (_x14 : p 2 1) (_x15 : p 2 2) (_x17 : p 2 4) : False := by
  exact h.tri 2 1 2 4 (by decide) _x14 _x15 _x17
theorem c53 (_x14 : p 2 1) (_x15 : p 2 2) (_x18 : p 2 5) : False := by
  exact h.tri 2 1 2 5 (by decide) _x14 _x15 _x18
theorem c54 (_x14 : p 2 1) (_x16 : p 2 3) (_x17 : p 2 4) : False := by
  exact h.tri 2 1 3 4 (by decide) _x14 _x16 _x17
theorem c55 (_x14 : p 2 1) (_x16 : p 2 3) (_x18 : p 2 5) : False := by
  exact h.tri 2 1 3 5 (by decide) _x14 _x16 _x18
theorem c56 (_x14 : p 2 1) (_x17 : p 2 4) (_x18 : p 2 5) : False := by
  exact h.tri 2 1 4 5 (by decide) _x14 _x17 _x18
theorem c57 (_x15 : p 2 2) (_x16 : p 2 3) (_x17 : p 2 4) : False := by
  exact h.tri 2 2 3 4 (by decide) _x15 _x16 _x17
theorem c58 (_x15 : p 2 2) (_x16 : p 2 3) (_x18 : p 2 5) : False := by
  exact h.tri 2 2 3 5 (by decide) _x15 _x16 _x18
theorem c59 (_x15 : p 2 2) (_x17 : p 2 4) (_x18 : p 2 5) : False := by
  exact h.tri 2 2 4 5 (by decide) _x15 _x17 _x18
theorem c60 (_x16 : p 2 3) (_x17 : p 2 4) (_x18 : p 2 5) : False := by
  exact h.tri 2 3 4 5 (by decide) _x16 _x17 _x18
theorem c61 (_x19 : p 3 0) (_x20 : p 3 1) (_x21 : p 3 2) : False := by
  exact h.tri 3 0 1 2 (by decide) _x19 _x20 _x21
theorem c62 (_x19 : p 3 0) (_x20 : p 3 1) (_x22 : p 3 3) : False := by
  exact h.tri 3 0 1 3 (by decide) _x19 _x20 _x22
theorem c63 (_x19 : p 3 0) (_x20 : p 3 1) (_x23 : p 3 4) : False := by
  exact h.tri 3 0 1 4 (by decide) _x19 _x20 _x23
theorem c64 (_x19 : p 3 0) (_x20 : p 3 1) (_x24 : p 3 5) : False := by
  exact h.tri 3 0 1 5 (by decide) _x19 _x20 _x24
theorem c65 (_x19 : p 3 0) (_x21 : p 3 2) (_x22 : p 3 3) : False := by
  exact h.tri 3 0 2 3 (by decide) _x19 _x21 _x22
theorem c66 (_x19 : p 3 0) (_x21 : p 3 2) (_x23 : p 3 4) : False := by
  exact h.tri 3 0 2 4 (by decide) _x19 _x21 _x23
theorem c67 (_x19 : p 3 0) (_x21 : p 3 2) (_x24 : p 3 5) : False := by
  exact h.tri 3 0 2 5 (by decide) _x19 _x21 _x24
theorem c68 (_x19 : p 3 0) (_x22 : p 3 3) (_x23 : p 3 4) : False := by
  exact h.tri 3 0 3 4 (by decide) _x19 _x22 _x23
theorem c69 (_x19 : p 3 0) (_x22 : p 3 3) (_x24 : p 3 5) : False := by
  exact h.tri 3 0 3 5 (by decide) _x19 _x22 _x24
theorem c70 (_x19 : p 3 0) (_x23 : p 3 4) (_x24 : p 3 5) : False := by
  exact h.tri 3 0 4 5 (by decide) _x19 _x23 _x24
theorem c71 (_x20 : p 3 1) (_x21 : p 3 2) (_x22 : p 3 3) : False := by
  exact h.tri 3 1 2 3 (by decide) _x20 _x21 _x22
theorem c72 (_x20 : p 3 1) (_x21 : p 3 2) (_x23 : p 3 4) : False := by
  exact h.tri 3 1 2 4 (by decide) _x20 _x21 _x23
theorem c73 (_x20 : p 3 1) (_x21 : p 3 2) (_x24 : p 3 5) : False := by
  exact h.tri 3 1 2 5 (by decide) _x20 _x21 _x24
theorem c74 (_x20 : p 3 1) (_x22 : p 3 3) (_x23 : p 3 4) : False := by
  exact h.tri 3 1 3 4 (by decide) _x20 _x22 _x23
theorem c75 (_x20 : p 3 1) (_x22 : p 3 3) (_x24 : p 3 5) : False := by
  exact h.tri 3 1 3 5 (by decide) _x20 _x22 _x24
theorem c76 (_x20 : p 3 1) (_x23 : p 3 4) (_x24 : p 3 5) : False := by
  exact h.tri 3 1 4 5 (by decide) _x20 _x23 _x24
theorem c77 (_x21 : p 3 2) (_x22 : p 3 3) (_x23 : p 3 4) : False := by
  exact h.tri 3 2 3 4 (by decide) _x21 _x22 _x23
theorem c78 (_x21 : p 3 2) (_x22 : p 3 3) (_x24 : p 3 5) : False := by
  exact h.tri 3 2 3 5 (by decide) _x21 _x22 _x24
theorem c79 (_x21 : p 3 2) (_x23 : p 3 4) (_x24 : p 3 5) : False := by
  exact h.tri 3 2 4 5 (by decide) _x21 _x23 _x24
theorem c80 (_x22 : p 3 3) (_x23 : p 3 4) (_x24 : p 3 5) : False := by
  exact h.tri 3 3 4 5 (by decide) _x22 _x23 _x24
theorem c81 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 0 1 2 (by decide) (by decide) _x1 _x7 _x8 _x14 _x15 _x21
theorem c82 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 0 1 3 (by decide) (by decide) _x1 _x7 _x8 _x14 _x16 _x22
theorem c83 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 0 1 4 (by decide) (by decide) _x1 _x7 _x8 _x14 _x17 _x23
theorem c84 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 0 1 5 (by decide) (by decide) _x1 _x7 _x8 _x14 _x18 _x24
theorem c85 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 0 2 1 (by decide) (by decide) _x1 _x7 _x9 _x15 _x14 _x20
theorem c86 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 0 2 3 (by decide) (by decide) _x1 _x7 _x9 _x15 _x16 _x22
theorem c87 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 0 2 4 (by decide) (by decide) _x1 _x7 _x9 _x15 _x17 _x23
theorem c88 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 0 2 5 (by decide) (by decide) _x1 _x7 _x9 _x15 _x18 _x24
theorem c89 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 0 3 1 (by decide) (by decide) _x1 _x7 _x10 _x16 _x14 _x20
theorem c90 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 0 3 2 (by decide) (by decide) _x1 _x7 _x10 _x16 _x15 _x21
theorem c91 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 0 3 4 (by decide) (by decide) _x1 _x7 _x10 _x16 _x17 _x23
theorem c92 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 0 3 5 (by decide) (by decide) _x1 _x7 _x10 _x16 _x18 _x24
theorem c93 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 0 4 1 (by decide) (by decide) _x1 _x7 _x11 _x17 _x14 _x20
theorem c94 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 0 4 2 (by decide) (by decide) _x1 _x7 _x11 _x17 _x15 _x21
theorem c95 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 0 4 3 (by decide) (by decide) _x1 _x7 _x11 _x17 _x16 _x22
theorem c96 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 0 4 5 (by decide) (by decide) _x1 _x7 _x11 _x17 _x18 _x24
theorem c97 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 0 5 1 (by decide) (by decide) _x1 _x7 _x12 _x18 _x14 _x20
theorem c98 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 0 5 2 (by decide) (by decide) _x1 _x7 _x12 _x18 _x15 _x21
theorem c99 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 0 5 3 (by decide) (by decide) _x1 _x7 _x12 _x18 _x16 _x22
theorem c100 (_x1 : ¬ p 0 0) (_x7 : ¬ p 1 0) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 0 5 4 (by decide) (by decide) _x1 _x7 _x12 _x18 _x17 _x23
theorem c101 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 1 0 2 (by decide) (by decide) _x2 _x8 _x7 _x13 _x15 _x21
theorem c102 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 1 0 3 (by decide) (by decide) _x2 _x8 _x7 _x13 _x16 _x22
theorem c103 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 1 0 4 (by decide) (by decide) _x2 _x8 _x7 _x13 _x17 _x23
theorem c104 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 1 0 5 (by decide) (by decide) _x2 _x8 _x7 _x13 _x18 _x24
theorem c105 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 1 2 0 (by decide) (by decide) _x2 _x8 _x9 _x15 _x13 _x19
theorem c106 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 1 2 3 (by decide) (by decide) _x2 _x8 _x9 _x15 _x16 _x22
theorem c107 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 1 2 4 (by decide) (by decide) _x2 _x8 _x9 _x15 _x17 _x23
theorem c108 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 1 2 5 (by decide) (by decide) _x2 _x8 _x9 _x15 _x18 _x24
theorem c109 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 1 3 0 (by decide) (by decide) _x2 _x8 _x10 _x16 _x13 _x19
theorem c110 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 1 3 2 (by decide) (by decide) _x2 _x8 _x10 _x16 _x15 _x21
theorem c111 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 1 3 4 (by decide) (by decide) _x2 _x8 _x10 _x16 _x17 _x23
theorem c112 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 1 3 5 (by decide) (by decide) _x2 _x8 _x10 _x16 _x18 _x24
theorem c113 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 1 4 0 (by decide) (by decide) _x2 _x8 _x11 _x17 _x13 _x19
theorem c114 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 1 4 2 (by decide) (by decide) _x2 _x8 _x11 _x17 _x15 _x21
theorem c115 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 1 4 3 (by decide) (by decide) _x2 _x8 _x11 _x17 _x16 _x22
theorem c116 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 1 4 5 (by decide) (by decide) _x2 _x8 _x11 _x17 _x18 _x24
theorem c117 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 1 5 0 (by decide) (by decide) _x2 _x8 _x12 _x18 _x13 _x19
theorem c118 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 1 5 2 (by decide) (by decide) _x2 _x8 _x12 _x18 _x15 _x21
theorem c119 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 1 5 3 (by decide) (by decide) _x2 _x8 _x12 _x18 _x16 _x22
theorem c120 (_x2 : ¬ p 0 1) (_x8 : ¬ p 1 1) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 1 5 4 (by decide) (by decide) _x2 _x8 _x12 _x18 _x17 _x23
theorem c121 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 2 0 1 (by decide) (by decide) _x3 _x9 _x7 _x13 _x14 _x20
theorem c122 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 2 0 3 (by decide) (by decide) _x3 _x9 _x7 _x13 _x16 _x22
theorem c123 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 2 0 4 (by decide) (by decide) _x3 _x9 _x7 _x13 _x17 _x23
theorem c124 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 2 0 5 (by decide) (by decide) _x3 _x9 _x7 _x13 _x18 _x24
theorem c125 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 2 1 0 (by decide) (by decide) _x3 _x9 _x8 _x14 _x13 _x19
theorem c126 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 2 1 3 (by decide) (by decide) _x3 _x9 _x8 _x14 _x16 _x22
theorem c127 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 2 1 4 (by decide) (by decide) _x3 _x9 _x8 _x14 _x17 _x23
theorem c128 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 2 1 5 (by decide) (by decide) _x3 _x9 _x8 _x14 _x18 _x24
theorem c129 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 2 3 0 (by decide) (by decide) _x3 _x9 _x10 _x16 _x13 _x19
theorem c130 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 2 3 1 (by decide) (by decide) _x3 _x9 _x10 _x16 _x14 _x20
theorem c131 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 2 3 4 (by decide) (by decide) _x3 _x9 _x10 _x16 _x17 _x23
theorem c132 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 2 3 5 (by decide) (by decide) _x3 _x9 _x10 _x16 _x18 _x24
theorem c133 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 2 4 0 (by decide) (by decide) _x3 _x9 _x11 _x17 _x13 _x19
theorem c134 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 2 4 1 (by decide) (by decide) _x3 _x9 _x11 _x17 _x14 _x20
theorem c135 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 2 4 3 (by decide) (by decide) _x3 _x9 _x11 _x17 _x16 _x22
theorem c136 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 2 4 5 (by decide) (by decide) _x3 _x9 _x11 _x17 _x18 _x24
theorem c137 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 2 5 0 (by decide) (by decide) _x3 _x9 _x12 _x18 _x13 _x19
theorem c138 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 2 5 1 (by decide) (by decide) _x3 _x9 _x12 _x18 _x14 _x20
theorem c140 (_x3 : ¬ p 0 2) (_x9 : ¬ p 1 2) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 2 5 4 (by decide) (by decide) _x3 _x9 _x12 _x18 _x17 _x23
theorem c141 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 3 0 1 (by decide) (by decide) _x4 _x10 _x7 _x13 _x14 _x20
theorem c142 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 3 0 2 (by decide) (by decide) _x4 _x10 _x7 _x13 _x15 _x21
theorem c143 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 3 0 4 (by decide) (by decide) _x4 _x10 _x7 _x13 _x17 _x23
theorem c144 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 3 0 5 (by decide) (by decide) _x4 _x10 _x7 _x13 _x18 _x24
theorem c145 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 3 1 0 (by decide) (by decide) _x4 _x10 _x8 _x14 _x13 _x19
theorem c146 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 3 1 2 (by decide) (by decide) _x4 _x10 _x8 _x14 _x15 _x21
theorem c147 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 3 1 4 (by decide) (by decide) _x4 _x10 _x8 _x14 _x17 _x23
theorem c148 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 3 1 5 (by decide) (by decide) _x4 _x10 _x8 _x14 _x18 _x24
theorem c150 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 3 2 1 (by decide) (by decide) _x4 _x10 _x9 _x15 _x14 _x20
theorem c151 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 3 2 4 (by decide) (by decide) _x4 _x10 _x9 _x15 _x17 _x23
theorem c152 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 3 2 5 (by decide) (by decide) _x4 _x10 _x9 _x15 _x18 _x24
theorem c153 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 3 4 0 (by decide) (by decide) _x4 _x10 _x11 _x17 _x13 _x19
theorem c155 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 3 4 2 (by decide) (by decide) _x4 _x10 _x11 _x17 _x15 _x21
theorem c156 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x11 : ¬ p 1 4) (_x17 : ¬ p 2 4) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 3 4 5 (by decide) (by decide) _x4 _x10 _x11 _x17 _x18 _x24
theorem c157 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 3 5 0 (by decide) (by decide) _x4 _x10 _x12 _x18 _x13 _x19
theorem c158 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 3 5 1 (by decide) (by decide) _x4 _x10 _x12 _x18 _x14 _x20
theorem c159 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 3 5 2 (by decide) (by decide) _x4 _x10 _x12 _x18 _x15 _x21
theorem c160 (_x4 : ¬ p 0 3) (_x10 : ¬ p 1 3) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 3 5 4 (by decide) (by decide) _x4 _x10 _x12 _x18 _x17 _x23
theorem c161 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 4 0 1 (by decide) (by decide) _x5 _x11 _x7 _x13 _x14 _x20
theorem c162 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 4 0 2 (by decide) (by decide) _x5 _x11 _x7 _x13 _x15 _x21
theorem c163 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 4 0 3 (by decide) (by decide) _x5 _x11 _x7 _x13 _x16 _x22
theorem c164 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 4 0 5 (by decide) (by decide) _x5 _x11 _x7 _x13 _x18 _x24
theorem c165 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 4 1 0 (by decide) (by decide) _x5 _x11 _x8 _x14 _x13 _x19
theorem c166 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 4 1 2 (by decide) (by decide) _x5 _x11 _x8 _x14 _x15 _x21
theorem c167 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 4 1 3 (by decide) (by decide) _x5 _x11 _x8 _x14 _x16 _x22
theorem c168 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 4 1 5 (by decide) (by decide) _x5 _x11 _x8 _x14 _x18 _x24
theorem c169 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 4 2 0 (by decide) (by decide) _x5 _x11 _x9 _x15 _x13 _x19
theorem c170 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 4 2 1 (by decide) (by decide) _x5 _x11 _x9 _x15 _x14 _x20
theorem c172 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x9 : ¬ p 1 2) (_x15 : ¬ p 2 2) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 4 2 5 (by decide) (by decide) _x5 _x11 _x9 _x15 _x18 _x24
theorem c173 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 4 3 0 (by decide) (by decide) _x5 _x11 _x10 _x16 _x13 _x19
theorem c174 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 4 3 1 (by decide) (by decide) _x5 _x11 _x10 _x16 _x14 _x20
theorem c176 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x10 : ¬ p 1 3) (_x16 : ¬ p 2 3) (_x18 : ¬ p 2 5) (_x24 : ¬ p 3 5) : False := by
  exact h.bad 0 1 2 3 4 3 5 (by decide) (by decide) _x5 _x11 _x10 _x16 _x18 _x24
theorem c177 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 4 5 0 (by decide) (by decide) _x5 _x11 _x12 _x18 _x13 _x19
theorem c178 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 4 5 1 (by decide) (by decide) _x5 _x11 _x12 _x18 _x14 _x20
theorem c179 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 4 5 2 (by decide) (by decide) _x5 _x11 _x12 _x18 _x15 _x21
theorem c180 (_x5 : ¬ p 0 4) (_x11 : ¬ p 1 4) (_x12 : ¬ p 1 5) (_x18 : ¬ p 2 5) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 4 5 3 (by decide) (by decide) _x5 _x11 _x12 _x18 _x16 _x22
theorem c181 (_x6 : ¬ p 0 5) (_x12 : ¬ p 1 5) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x14 : ¬ p 2 1) (_x20 : ¬ p 3 1) : False := by
  exact h.bad 0 1 2 3 5 0 1 (by decide) (by decide) _x6 _x12 _x7 _x13 _x14 _x20
theorem c182 (_x6 : ¬ p 0 5) (_x12 : ¬ p 1 5) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x15 : ¬ p 2 2) (_x21 : ¬ p 3 2) : False := by
  exact h.bad 0 1 2 3 5 0 2 (by decide) (by decide) _x6 _x12 _x7 _x13 _x15 _x21
theorem c183 (_x6 : ¬ p 0 5) (_x12 : ¬ p 1 5) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x16 : ¬ p 2 3) (_x22 : ¬ p 3 3) : False := by
  exact h.bad 0 1 2 3 5 0 3 (by decide) (by decide) _x6 _x12 _x7 _x13 _x16 _x22
theorem c184 (_x6 : ¬ p 0 5) (_x12 : ¬ p 1 5) (_x7 : ¬ p 1 0) (_x13 : ¬ p 2 0) (_x17 : ¬ p 2 4) (_x23 : ¬ p 3 4) : False := by
  exact h.bad 0 1 2 3 5 0 4 (by decide) (by decide) _x6 _x12 _x7 _x13 _x17 _x23
theorem c185 (_x6 : ¬ p 0 5) (_x12 : ¬ p 1 5) (_x8 : ¬ p 1 1) (_x14 : ¬ p 2 1) (_x13 : ¬ p 2 0) (_x19 : ¬ p 3 0) : False := by
  exact h.bad 0 1 2 3 5 1 0 (by decide) (by decide) _x6 _x12 _x8 _x14 _x13 _x19
end A5.Gap4
