import A5FourRamDefs
namespace A5.FourRam
variable {p:P} (h:Bad p)
include h
theorem c1 (_x3 : p 0 3) (_x1 : p 0 1) (_x6 : p 1 2) (_x10 : p 2 3) : False := by
  exact (h.ban4 0 1 2 3 (by decide)).1 _x3 _x1 _x6 _x10
theorem c2 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x6 : ¬ p 1 2) (_x10 : ¬ p 2 3) : False := by
  exact (h.ban4 0 1 2 3 (by decide)).2 _x3 _x1 _x6 _x10
theorem c3 (_x2 : p 0 2) (_x1 : p 0 1) (_x7 : p 1 3) (_x10 : p 2 3) : False := by
  exact (h.ban4 0 1 3 2 (by decide)).1 _x2 _x1 _x7 _x10
theorem c4 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 3) (_x10 : ¬ p 2 3) : False := by
  exact (h.ban4 0 1 3 2 (by decide)).2 _x2 _x1 _x7 _x10
theorem c5 (_x3 : p 0 3) (_x2 : p 0 2) (_x6 : p 1 2) (_x7 : p 1 3) : False := by
  exact (h.ban4 0 2 1 3 (by decide)).1 _x3 _x2 _x6 _x7
theorem c6 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x6 : ¬ p 1 2) (_x7 : ¬ p 1 3) : False := by
  exact (h.ban4 0 2 1 3 (by decide)).2 _x3 _x2 _x6 _x7
theorem c8 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x6 : ¬ p 1 2) (_x11 : ¬ p 2 4) : False := by
  exact (h.ban4 0 1 2 4 (by decide)).2 _x4 _x1 _x6 _x11
theorem c10 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 4) (_x11 : ¬ p 2 4) : False := by
  exact (h.ban4 0 1 4 2 (by decide)).2 _x2 _x1 _x8 _x11
theorem c11 (_x4 : p 0 4) (_x2 : p 0 2) (_x6 : p 1 2) (_x8 : p 1 4) : False := by
  exact (h.ban4 0 2 1 4 (by decide)).1 _x4 _x2 _x6 _x8
theorem c12 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x6 : ¬ p 1 2) (_x8 : ¬ p 1 4) : False := by
  exact (h.ban4 0 2 1 4 (by decide)).2 _x4 _x2 _x6 _x8
theorem c13 (_x5 : p 0 5) (_x1 : p 0 1) (_x6 : p 1 2) (_x12 : p 2 5) : False := by
  exact (h.ban4 0 1 2 5 (by decide)).1 _x5 _x1 _x6 _x12
theorem c14 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x6 : ¬ p 1 2) (_x12 : ¬ p 2 5) : False := by
  exact (h.ban4 0 1 2 5 (by decide)).2 _x5 _x1 _x6 _x12
theorem c15 (_x2 : p 0 2) (_x1 : p 0 1) (_x9 : p 1 5) (_x12 : p 2 5) : False := by
  exact (h.ban4 0 1 5 2 (by decide)).1 _x2 _x1 _x9 _x12
theorem c16 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 5) (_x12 : ¬ p 2 5) : False := by
  exact (h.ban4 0 1 5 2 (by decide)).2 _x2 _x1 _x9 _x12
theorem c17 (_x5 : p 0 5) (_x2 : p 0 2) (_x6 : p 1 2) (_x9 : p 1 5) : False := by
  exact (h.ban4 0 2 1 5 (by decide)).1 _x5 _x2 _x6 _x9
theorem c18 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x6 : ¬ p 1 2) (_x9 : ¬ p 1 5) : False := by
  exact (h.ban4 0 2 1 5 (by decide)).2 _x5 _x2 _x6 _x9
theorem c19 (_x4 : p 0 4) (_x1 : p 0 1) (_x7 : p 1 3) (_x13 : p 3 4) : False := by
  exact (h.ban4 0 1 3 4 (by decide)).1 _x4 _x1 _x7 _x13
theorem c20 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 3) (_x13 : ¬ p 3 4) : False := by
  exact (h.ban4 0 1 3 4 (by decide)).2 _x4 _x1 _x7 _x13
theorem c21 (_x3 : p 0 3) (_x1 : p 0 1) (_x8 : p 1 4) (_x13 : p 3 4) : False := by
  exact (h.ban4 0 1 4 3 (by decide)).1 _x3 _x1 _x8 _x13
theorem c22 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 4) (_x13 : ¬ p 3 4) : False := by
  exact (h.ban4 0 1 4 3 (by decide)).2 _x3 _x1 _x8 _x13
theorem c23 (_x4 : p 0 4) (_x3 : p 0 3) (_x7 : p 1 3) (_x8 : p 1 4) : False := by
  exact (h.ban4 0 3 1 4 (by decide)).1 _x4 _x3 _x7 _x8
theorem c24 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x7 : ¬ p 1 3) (_x8 : ¬ p 1 4) : False := by
  exact (h.ban4 0 3 1 4 (by decide)).2 _x4 _x3 _x7 _x8
theorem c25 (_x5 : p 0 5) (_x1 : p 0 1) (_x7 : p 1 3) (_x14 : p 3 5) : False := by
  exact (h.ban4 0 1 3 5 (by decide)).1 _x5 _x1 _x7 _x14
theorem c26 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 3) (_x14 : ¬ p 3 5) : False := by
  exact (h.ban4 0 1 3 5 (by decide)).2 _x5 _x1 _x7 _x14
theorem c27 (_x3 : p 0 3) (_x1 : p 0 1) (_x9 : p 1 5) (_x14 : p 3 5) : False := by
  exact (h.ban4 0 1 5 3 (by decide)).1 _x3 _x1 _x9 _x14
theorem c28 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 5) (_x14 : ¬ p 3 5) : False := by
  exact (h.ban4 0 1 5 3 (by decide)).2 _x3 _x1 _x9 _x14
theorem c29 (_x5 : p 0 5) (_x3 : p 0 3) (_x7 : p 1 3) (_x9 : p 1 5) : False := by
  exact (h.ban4 0 3 1 5 (by decide)).1 _x5 _x3 _x7 _x9
theorem c30 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x7 : ¬ p 1 3) (_x9 : ¬ p 1 5) : False := by
  exact (h.ban4 0 3 1 5 (by decide)).2 _x5 _x3 _x7 _x9
theorem c31 (_x5 : p 0 5) (_x1 : p 0 1) (_x8 : p 1 4) (_x15 : p 4 5) : False := by
  exact (h.ban4 0 1 4 5 (by decide)).1 _x5 _x1 _x8 _x15
theorem c32 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 4) (_x15 : ¬ p 4 5) : False := by
  exact (h.ban4 0 1 4 5 (by decide)).2 _x5 _x1 _x8 _x15
theorem c33 (_x4 : p 0 4) (_x1 : p 0 1) (_x9 : p 1 5) (_x15 : p 4 5) : False := by
  exact (h.ban4 0 1 5 4 (by decide)).1 _x4 _x1 _x9 _x15
theorem c34 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 5) (_x15 : ¬ p 4 5) : False := by
  exact (h.ban4 0 1 5 4 (by decide)).2 _x4 _x1 _x9 _x15
theorem c35 (_x5 : p 0 5) (_x4 : p 0 4) (_x8 : p 1 4) (_x9 : p 1 5) : False := by
  exact (h.ban4 0 4 1 5 (by decide)).1 _x5 _x4 _x8 _x9
theorem c36 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x8 : ¬ p 1 4) (_x9 : ¬ p 1 5) : False := by
  exact (h.ban4 0 4 1 5 (by decide)).2 _x5 _x4 _x8 _x9
theorem c37 (_x4 : p 0 4) (_x2 : p 0 2) (_x10 : p 2 3) (_x13 : p 3 4) : False := by
  exact (h.ban4 0 2 3 4 (by decide)).1 _x4 _x2 _x10 _x13
theorem c38 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x10 : ¬ p 2 3) (_x13 : ¬ p 3 4) : False := by
  exact (h.ban4 0 2 3 4 (by decide)).2 _x4 _x2 _x10 _x13
theorem c39 (_x3 : p 0 3) (_x2 : p 0 2) (_x11 : p 2 4) (_x13 : p 3 4) : False := by
  exact (h.ban4 0 2 4 3 (by decide)).1 _x3 _x2 _x11 _x13
theorem c40 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x11 : ¬ p 2 4) (_x13 : ¬ p 3 4) : False := by
  exact (h.ban4 0 2 4 3 (by decide)).2 _x3 _x2 _x11 _x13
theorem c41 (_x4 : p 0 4) (_x3 : p 0 3) (_x10 : p 2 3) (_x11 : p 2 4) : False := by
  exact (h.ban4 0 3 2 4 (by decide)).1 _x4 _x3 _x10 _x11
theorem c43 (_x5 : p 0 5) (_x2 : p 0 2) (_x10 : p 2 3) (_x14 : p 3 5) : False := by
  exact (h.ban4 0 2 3 5 (by decide)).1 _x5 _x2 _x10 _x14
theorem c44 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x10 : ¬ p 2 3) (_x14 : ¬ p 3 5) : False := by
  exact (h.ban4 0 2 3 5 (by decide)).2 _x5 _x2 _x10 _x14
theorem c45 (_x3 : p 0 3) (_x2 : p 0 2) (_x12 : p 2 5) (_x14 : p 3 5) : False := by
  exact (h.ban4 0 2 5 3 (by decide)).1 _x3 _x2 _x12 _x14
theorem c46 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 5) (_x14 : ¬ p 3 5) : False := by
  exact (h.ban4 0 2 5 3 (by decide)).2 _x3 _x2 _x12 _x14
theorem c47 (_x5 : p 0 5) (_x3 : p 0 3) (_x10 : p 2 3) (_x12 : p 2 5) : False := by
  exact (h.ban4 0 3 2 5 (by decide)).1 _x5 _x3 _x10 _x12
theorem c48 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x10 : ¬ p 2 3) (_x12 : ¬ p 2 5) : False := by
  exact (h.ban4 0 3 2 5 (by decide)).2 _x5 _x3 _x10 _x12
theorem c49 (_x5 : p 0 5) (_x2 : p 0 2) (_x11 : p 2 4) (_x15 : p 4 5) : False := by
  exact (h.ban4 0 2 4 5 (by decide)).1 _x5 _x2 _x11 _x15
theorem c50 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x11 : ¬ p 2 4) (_x15 : ¬ p 4 5) : False := by
  exact (h.ban4 0 2 4 5 (by decide)).2 _x5 _x2 _x11 _x15
theorem c51 (_x4 : p 0 4) (_x2 : p 0 2) (_x12 : p 2 5) (_x15 : p 4 5) : False := by
  exact (h.ban4 0 2 5 4 (by decide)).1 _x4 _x2 _x12 _x15
theorem c52 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 5) (_x15 : ¬ p 4 5) : False := by
  exact (h.ban4 0 2 5 4 (by decide)).2 _x4 _x2 _x12 _x15
theorem c53 (_x5 : p 0 5) (_x4 : p 0 4) (_x11 : p 2 4) (_x12 : p 2 5) : False := by
  exact (h.ban4 0 4 2 5 (by decide)).1 _x5 _x4 _x11 _x12
theorem c54 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x11 : ¬ p 2 4) (_x12 : ¬ p 2 5) : False := by
  exact (h.ban4 0 4 2 5 (by decide)).2 _x5 _x4 _x11 _x12
theorem c55 (_x5 : p 0 5) (_x3 : p 0 3) (_x13 : p 3 4) (_x15 : p 4 5) : False := by
  exact (h.ban4 0 3 4 5 (by decide)).1 _x5 _x3 _x13 _x15
theorem c56 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x13 : ¬ p 3 4) (_x15 : ¬ p 4 5) : False := by
  exact (h.ban4 0 3 4 5 (by decide)).2 _x5 _x3 _x13 _x15
theorem c57 (_x4 : p 0 4) (_x3 : p 0 3) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  exact (h.ban4 0 3 5 4 (by decide)).1 _x4 _x3 _x14 _x15
theorem c58 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x14 : ¬ p 3 5) (_x15 : ¬ p 4 5) : False := by
  exact (h.ban4 0 3 5 4 (by decide)).2 _x4 _x3 _x14 _x15
theorem c59 (_x5 : p 0 5) (_x4 : p 0 4) (_x13 : p 3 4) (_x14 : p 3 5) : False := by
  exact (h.ban4 0 4 3 5 (by decide)).1 _x5 _x4 _x13 _x14
theorem c60 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x13 : ¬ p 3 4) (_x14 : ¬ p 3 5) : False := by
  exact (h.ban4 0 4 3 5 (by decide)).2 _x5 _x4 _x13 _x14
theorem c61 (_x8 : p 1 4) (_x6 : p 1 2) (_x10 : p 2 3) (_x13 : p 3 4) : False := by
  exact (h.ban4 1 2 3 4 (by decide)).1 _x8 _x6 _x10 _x13
theorem c62 (_x8 : ¬ p 1 4) (_x6 : ¬ p 1 2) (_x10 : ¬ p 2 3) (_x13 : ¬ p 3 4) : False := by
  exact (h.ban4 1 2 3 4 (by decide)).2 _x8 _x6 _x10 _x13
theorem c63 (_x7 : p 1 3) (_x6 : p 1 2) (_x11 : p 2 4) (_x13 : p 3 4) : False := by
  exact (h.ban4 1 2 4 3 (by decide)).1 _x7 _x6 _x11 _x13
theorem c64 (_x7 : ¬ p 1 3) (_x6 : ¬ p 1 2) (_x11 : ¬ p 2 4) (_x13 : ¬ p 3 4) : False := by
  exact (h.ban4 1 2 4 3 (by decide)).2 _x7 _x6 _x11 _x13
theorem c65 (_x8 : p 1 4) (_x7 : p 1 3) (_x10 : p 2 3) (_x11 : p 2 4) : False := by
  exact (h.ban4 1 3 2 4 (by decide)).1 _x8 _x7 _x10 _x11
theorem c66 (_x8 : ¬ p 1 4) (_x7 : ¬ p 1 3) (_x10 : ¬ p 2 3) (_x11 : ¬ p 2 4) : False := by
  exact (h.ban4 1 3 2 4 (by decide)).2 _x8 _x7 _x10 _x11
theorem c67 (_x9 : p 1 5) (_x6 : p 1 2) (_x10 : p 2 3) (_x14 : p 3 5) : False := by
  exact (h.ban4 1 2 3 5 (by decide)).1 _x9 _x6 _x10 _x14
theorem c68 (_x9 : ¬ p 1 5) (_x6 : ¬ p 1 2) (_x10 : ¬ p 2 3) (_x14 : ¬ p 3 5) : False := by
  exact (h.ban4 1 2 3 5 (by decide)).2 _x9 _x6 _x10 _x14
theorem c69 (_x7 : p 1 3) (_x6 : p 1 2) (_x12 : p 2 5) (_x14 : p 3 5) : False := by
  exact (h.ban4 1 2 5 3 (by decide)).1 _x7 _x6 _x12 _x14
theorem c70 (_x7 : ¬ p 1 3) (_x6 : ¬ p 1 2) (_x12 : ¬ p 2 5) (_x14 : ¬ p 3 5) : False := by
  exact (h.ban4 1 2 5 3 (by decide)).2 _x7 _x6 _x12 _x14
theorem c71 (_x9 : p 1 5) (_x7 : p 1 3) (_x10 : p 2 3) (_x12 : p 2 5) : False := by
  exact (h.ban4 1 3 2 5 (by decide)).1 _x9 _x7 _x10 _x12
theorem c72 (_x9 : ¬ p 1 5) (_x7 : ¬ p 1 3) (_x10 : ¬ p 2 3) (_x12 : ¬ p 2 5) : False := by
  exact (h.ban4 1 3 2 5 (by decide)).2 _x9 _x7 _x10 _x12
theorem c73 (_x9 : p 1 5) (_x6 : p 1 2) (_x11 : p 2 4) (_x15 : p 4 5) : False := by
  exact (h.ban4 1 2 4 5 (by decide)).1 _x9 _x6 _x11 _x15
theorem c74 (_x9 : ¬ p 1 5) (_x6 : ¬ p 1 2) (_x11 : ¬ p 2 4) (_x15 : ¬ p 4 5) : False := by
  exact (h.ban4 1 2 4 5 (by decide)).2 _x9 _x6 _x11 _x15
theorem c75 (_x8 : p 1 4) (_x6 : p 1 2) (_x12 : p 2 5) (_x15 : p 4 5) : False := by
  exact (h.ban4 1 2 5 4 (by decide)).1 _x8 _x6 _x12 _x15
theorem c76 (_x8 : ¬ p 1 4) (_x6 : ¬ p 1 2) (_x12 : ¬ p 2 5) (_x15 : ¬ p 4 5) : False := by
  exact (h.ban4 1 2 5 4 (by decide)).2 _x8 _x6 _x12 _x15
theorem c77 (_x9 : p 1 5) (_x8 : p 1 4) (_x11 : p 2 4) (_x12 : p 2 5) : False := by
  exact (h.ban4 1 4 2 5 (by decide)).1 _x9 _x8 _x11 _x12
theorem c78 (_x9 : ¬ p 1 5) (_x8 : ¬ p 1 4) (_x11 : ¬ p 2 4) (_x12 : ¬ p 2 5) : False := by
  exact (h.ban4 1 4 2 5 (by decide)).2 _x9 _x8 _x11 _x12
theorem c79 (_x9 : p 1 5) (_x7 : p 1 3) (_x13 : p 3 4) (_x15 : p 4 5) : False := by
  exact (h.ban4 1 3 4 5 (by decide)).1 _x9 _x7 _x13 _x15
theorem c80 (_x9 : ¬ p 1 5) (_x7 : ¬ p 1 3) (_x13 : ¬ p 3 4) (_x15 : ¬ p 4 5) : False := by
  exact (h.ban4 1 3 4 5 (by decide)).2 _x9 _x7 _x13 _x15
theorem c81 (_x8 : p 1 4) (_x7 : p 1 3) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  exact (h.ban4 1 3 5 4 (by decide)).1 _x8 _x7 _x14 _x15
theorem c82 (_x8 : ¬ p 1 4) (_x7 : ¬ p 1 3) (_x14 : ¬ p 3 5) (_x15 : ¬ p 4 5) : False := by
  exact (h.ban4 1 3 5 4 (by decide)).2 _x8 _x7 _x14 _x15
theorem c83 (_x9 : p 1 5) (_x8 : p 1 4) (_x13 : p 3 4) (_x14 : p 3 5) : False := by
  exact (h.ban4 1 4 3 5 (by decide)).1 _x9 _x8 _x13 _x14
theorem c84 (_x9 : ¬ p 1 5) (_x8 : ¬ p 1 4) (_x13 : ¬ p 3 4) (_x14 : ¬ p 3 5) : False := by
  exact (h.ban4 1 4 3 5 (by decide)).2 _x9 _x8 _x13 _x14
theorem c85 (_x12 : p 2 5) (_x10 : p 2 3) (_x13 : p 3 4) (_x15 : p 4 5) : False := by
  exact (h.ban4 2 3 4 5 (by decide)).1 _x12 _x10 _x13 _x15
theorem c86 (_x12 : ¬ p 2 5) (_x10 : ¬ p 2 3) (_x13 : ¬ p 3 4) (_x15 : ¬ p 4 5) : False := by
  exact (h.ban4 2 3 4 5 (by decide)).2 _x12 _x10 _x13 _x15
theorem c87 (_x11 : p 2 4) (_x10 : p 2 3) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  exact (h.ban4 2 3 5 4 (by decide)).1 _x11 _x10 _x14 _x15
theorem c88 (_x11 : ¬ p 2 4) (_x10 : ¬ p 2 3) (_x14 : ¬ p 3 5) (_x15 : ¬ p 4 5) : False := by
  exact (h.ban4 2 3 5 4 (by decide)).2 _x11 _x10 _x14 _x15
theorem c89 (_x12 : p 2 5) (_x11 : p 2 4) (_x13 : p 3 4) (_x14 : p 3 5) : False := by
  exact (h.ban4 2 4 3 5 (by decide)).1 _x12 _x11 _x13 _x14
theorem c90 (_x12 : ¬ p 2 5) (_x11 : ¬ p 2 4) (_x13 : ¬ p 3 4) (_x14 : ¬ p 3 5) : False := by
  exact (h.ban4 2 4 3 5 (by decide)).2 _x12 _x11 _x13 _x14
theorem c91 (_x9 : p 1 5) (_x12 : p 2 5) (_x13 : p 3 4) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 2 4 := fun t => c89 h _x12 t _x13 _x14
  have h1 : ¬ p 2 3 := fun t => c85 h _x12 t _x13 _x15
  have h2 : ¬ p 1 3 := fun t => c79 h _x9 t _x13 _x15
  have h3 : ¬ p 1 4 := fun t => c83 h _x9 t _x13 _x14
  exact c66 h h3 h2 h1 h0
theorem c92 (_x5 : p 0 5) (_x6 : ¬ p 1 2) (_x7 : p 1 3) (_x10 : ¬ p 2 3) (_x13 : p 3 4) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 0 3 := fun t => c55 h _x5 t _x13 _x15
  have h1 : ¬ p 0 1 := fun t => c25 h _x5 t _x7 _x14
  exact c2 h h0 h1 _x6 _x10
theorem c93 (_x8 : ¬ p 1 4) (_x12 : p 2 5) (_x13 : p 3 4) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 1 5 := fun t => c91 h t _x12 _x13 _x14 _x15
  have h1 : ¬ p 2 4 := fun t => c89 h _x12 t _x13 _x14
  have h2 : ¬ p 2 3 := fun t => c85 h _x12 t _x13 _x15
  have h3 : p 1 3 := Classical.byContradiction (fun t => c66 h _x8 t h2 h1)
  have h4 : ¬ p 1 2 := fun t => c69 h h3 t _x12 _x14
  have h5 : ¬ p 0 5 := fun t => c92 h t h4 h3 h2 _x13 _x14 _x15
  have h6 : p 0 2 := Classical.byContradiction (fun t => c18 h h5 t h4 h0)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c36 h h5 t _x8 h0)
  exact c51 h h7 h6 _x12 _x15
theorem c94 (_x5 : ¬ p 0 5) (_x7 : ¬ p 1 3) (_x6 : ¬ p 1 2) (_x9 : ¬ p 1 5) (_x12 : p 2 5) (_x14 : p 3 5) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c18 h _x5 t _x6 _x9)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c30 h _x5 t _x7 _x9)
  exact c45 h h1 h0 _x12 _x14
theorem c95 (_x12 : p 2 5) (_x13 : p 3 4) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 2 3 := fun t => c85 h _x12 t _x13 _x15
  have h1 : ¬ p 1 5 := fun t => c91 h t _x12 _x13 _x14 _x15
  have h2 : p 1 4 := Classical.byContradiction (fun t => c93 h t _x12 _x13 _x14 _x15)
  have h3 : ¬ p 1 2 := fun t => c75 h h2 t _x12 _x15
  have h4 : ¬ p 1 3 := fun t => c81 h h2 t _x14 _x15
  have h5 : p 0 5 := Classical.byContradiction (fun t => c94 h t h4 h3 h1 _x12 _x14)
  have h6 : ¬ p 0 1 := fun t => c31 h h5 t h2 _x15
  have h7 : ¬ p 0 3 := fun t => c55 h h5 t _x13 _x15
  exact c2 h h7 h6 h3 h0
theorem c96 (_x5 : p 0 5) (_x9 : ¬ p 1 5) (_x8 : p 1 4) (_x12 : ¬ p 2 5) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c81 h _x8 t _x14 _x15
  have h1 : p 2 3 := Classical.byContradiction (fun t => c72 h _x9 h0 t _x12)
  have h2 : ¬ p 0 1 := fun t => c31 h _x5 t _x8 _x15
  have h3 : ¬ p 0 2 := fun t => c43 h _x5 t h1 _x14
  exact c16 h h3 h2 _x9 _x12
theorem c97 (_x8 : p 1 4) (_x13 : p 3 4) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c95 h t _x13 _x14 _x15
  have h1 : ¬ p 1 3 := fun t => c81 h _x8 t _x14 _x15
  have h2 : ¬ p 1 5 := fun t => c83 h t _x8 _x13 _x14
  have h3 : p 2 3 := Classical.byContradiction (fun t => c72 h h2 h1 t h0)
  have h4 : ¬ p 1 2 := fun t => c61 h _x8 t h3 _x13
  have h5 : ¬ p 0 5 := fun t => c96 h t h2 _x8 h0 _x14 _x15
  have h6 : p 0 1 := Classical.byContradiction (fun t => c14 h h5 t h4 h0)
  have h7 : p 0 3 := Classical.byContradiction (fun t => c30 h h5 t h1 h2)
  exact c21 h h7 h6 _x8 _x13
theorem c98 (_x9 : ¬ p 1 5) (_x5 : ¬ p 0 5) (_x13 : p 3 4) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 1 4 := fun t => c97 h t _x13 _x14 _x15
  have h1 : ¬ p 2 5 := fun t => c95 h t _x13 _x14 _x15
  have h2 : p 2 4 := Classical.byContradiction (fun t => c78 h _x9 h0 t h1)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c36 h _x5 t h0 _x9)
  have h4 : ¬ p 2 3 := fun t => c87 h h2 t _x14 _x15
  have h5 : ¬ p 0 3 := fun t => c57 h h3 t _x14 _x15
  exact c48 h _x5 h5 h4 h1
theorem c99 (_x10 : ¬ p 2 3) (_x7 : ¬ p 1 3) (_x9 : p 1 5) (_x5 : ¬ p 0 5) (_x8 : ¬ p 1 4) (_x12 : ¬ p 2 5) (_x13 : p 3 4) (_x14 : p 3 5) : False := by
  have h0 : p 0 3 := Classical.byContradiction (fun t => c48 h _x5 t _x10 _x12)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c66 h _x8 _x7 _x10 t)
  have h2 : ¬ p 0 1 := fun t => c27 h h0 t _x9 _x14
  have h3 : ¬ p 0 2 := fun t => c39 h h0 t h1 _x13
  exact c4 h h3 h2 _x7 _x10
theorem c100 (_x5 : ¬ p 0 5) (_x13 : p 3 4) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 1 4 := fun t => c97 h t _x13 _x14 _x15
  have h1 : ¬ p 2 5 := fun t => c95 h t _x13 _x14 _x15
  have h2 : p 1 5 := Classical.byContradiction (fun t => c98 h t _x5 _x13 _x14 _x15)
  have h3 : ¬ p 1 3 := fun t => c79 h h2 t _x13 _x15
  have h4 : p 2 3 := Classical.byContradiction (fun t => c99 h t h3 h2 _x5 h0 h1 _x13 _x14)
  have h5 : ¬ p 2 4 := fun t => c87 h t h4 _x14 _x15
  have h6 : ¬ p 1 2 := fun t => c67 h h2 t h4 _x14
  have h7 : p 0 4 := Classical.byContradiction (fun t => c54 h _x5 t h5 h1)
  have h8 : p 0 1 := Classical.byContradiction (fun t => c14 h _x5 t h6 h1)
  exact c33 h h7 h8 h2 _x15
theorem c101 (_x13 : p 3 4) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c95 h t _x13 _x14 _x15
  have h1 : ¬ p 1 4 := fun t => c97 h t _x13 _x14 _x15
  have h2 : p 0 5 := Classical.byContradiction (fun t => c100 h t _x13 _x14 _x15)
  have h3 : ¬ p 0 3 := fun t => c55 h h2 t _x13 _x15
  have h4 : ¬ p 0 4 := fun t => c59 h h2 t _x13 _x14
  have h5 : p 1 3 := Classical.byContradiction (fun t => c24 h h4 h3 t h1)
  have h6 : ¬ p 1 5 := fun t => c79 h t h5 _x13 _x15
  have h7 : ¬ p 0 1 := fun t => c25 h h2 t h5 _x14
  have h8 : p 2 4 := Classical.byContradiction (fun t => c78 h h6 h1 t h0)
  have h9 : p 0 2 := Classical.byContradiction (fun t => c16 h t h7 h6 h0)
  exact c49 h h2 h9 h8 _x15
theorem c102 (_x9 : ¬ p 1 5) (_x5 : p 0 5) (_x8 : ¬ p 1 4) (_x12 : ¬ p 2 5) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : p 2 4 := Classical.byContradiction (fun t => c78 h _x9 _x8 t _x12)
  have h1 : ¬ p 0 2 := fun t => c49 h _x5 t h0 _x15
  have h2 : ¬ p 2 3 := fun t => c87 h h0 t _x14 _x15
  have h3 : p 0 1 := Classical.byContradiction (fun t => c16 h h1 t _x9 _x12)
  have h4 : p 1 3 := Classical.byContradiction (fun t => c72 h _x9 t h2 _x12)
  exact c25 h _x5 h3 h4 _x14
theorem c103 (_x11 : p 2 4) (_x9 : p 1 5) (_x8 : ¬ p 1 4) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c101 h t _x14 _x15
  have h1 : ¬ p 2 3 := fun t => c87 h _x11 t _x14 _x15
  have h2 : ¬ p 1 2 := fun t => c73 h _x9 t _x11 _x15
  exact c62 h _x8 h2 h1 h0
theorem c104 (_x7 : p 1 3) (_x9 : p 1 5) (_x5 : p 0 5) (_x8 : ¬ p 1 4) (_x13 : ¬ p 3 4) (_x14 : p 3 5) : False := by
  have h0 : ¬ p 0 3 := fun t => c29 h _x5 t _x7 _x9
  have h1 : ¬ p 0 1 := fun t => c25 h _x5 t _x7 _x14
  exact c22 h h0 h1 _x8 _x13
theorem c105 (_x5 : p 0 5) (_x8 : ¬ p 1 4) (_x12 : ¬ p 2 5) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c101 h t _x14 _x15
  have h1 : p 1 5 := Classical.byContradiction (fun t => c102 h t _x5 _x8 _x12 _x14 _x15)
  have h2 : ¬ p 2 4 := fun t => c103 h t h1 _x8 _x14 _x15
  have h3 : ¬ p 1 3 := fun t => c104 h t h1 _x5 _x8 h0 _x14
  have h4 : p 1 2 := Classical.byContradiction (fun t => c64 h h3 t h2 h0)
  have h5 : p 2 3 := Classical.byContradiction (fun t => c66 h _x8 h3 t h2)
  exact c67 h h1 h4 h5 _x14
theorem c106 (_x9 : p 1 5) (_x8 : ¬ p 1 4) (_x12 : ¬ p 2 5) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 0 5 := fun t => c105 h t _x8 _x12 _x14 _x15
  have h1 : ¬ p 3 4 := fun t => c101 h t _x14 _x15
  have h2 : ¬ p 2 4 := fun t => c103 h t _x9 _x8 _x14 _x15
  have h3 : p 0 4 := Classical.byContradiction (fun t => c54 h h0 t h2 _x12)
  have h4 : ¬ p 0 1 := fun t => c33 h h3 t _x9 _x15
  have h5 : ¬ p 0 3 := fun t => c57 h h3 t _x14 _x15
  exact c22 h h5 h4 _x8 h1
theorem c107 (_x8 : ¬ p 1 4) (_x12 : ¬ p 2 5) (_x15 : p 4 5) (_x14 : p 3 5) : False := by
  have h0 : ¬ p 0 5 := fun t => c105 h t _x8 _x12 _x14 _x15
  have h1 : ¬ p 1 5 := fun t => c106 h t _x8 _x12 _x14 _x15
  have h2 : p 2 4 := Classical.byContradiction (fun t => c78 h h1 _x8 t _x12)
  have h3 : p 0 4 := Classical.byContradiction (fun t => c36 h h0 t _x8 h1)
  have h4 : ¬ p 2 3 := fun t => c87 h h2 t _x14 _x15
  have h5 : ¬ p 0 3 := fun t => c57 h h3 t _x14 _x15
  exact c48 h h0 h5 h4 _x12
theorem c108 (_x9 : ¬ p 1 5) (_x5 : ¬ p 0 5) (_x12 : ¬ p 2 5) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : p 1 4 := Classical.byContradiction (fun t => c107 h t _x12 _x15 _x14)
  have h1 : ¬ p 1 3 := fun t => c81 h h0 t _x14 _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c30 h _x5 t h1 _x9)
  have h3 : p 2 3 := Classical.byContradiction (fun t => c72 h _x9 h1 t _x12)
  have h4 : ¬ p 0 4 := fun t => c57 h t h2 _x14 _x15
  have h5 : ¬ p 2 4 := fun t => c87 h t h3 _x14 _x15
  exact c54 h _x5 h4 h5 _x12
theorem c109 (_x11 : ¬ p 2 4) (_x5 : ¬ p 0 5) (_x12 : ¬ p 2 5) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c108 h t _x5 _x12 _x14 _x15)
  have h1 : p 1 4 := Classical.byContradiction (fun t => c107 h t _x12 _x15 _x14)
  have h2 : ¬ p 1 3 := fun t => c81 h h1 t _x14 _x15
  have h3 : ¬ p 3 4 := fun t => c101 h t _x14 _x15
  have h4 : p 0 4 := Classical.byContradiction (fun t => c54 h _x5 t _x11 _x12)
  have h5 : p 1 2 := Classical.byContradiction (fun t => c64 h h2 t _x11 h3)
  have h6 : ¬ p 0 1 := fun t => c33 h h4 t h0 _x15
  have h7 : ¬ p 0 2 := fun t => c11 h h4 t h5 h1
  have h8 : ¬ p 2 3 := fun t => c67 h h0 h5 t _x14
  exact c4 h h7 h6 h2 h8
theorem c110 (_x5 : ¬ p 0 5) (_x12 : ¬ p 2 5) (_x15 : p 4 5) (_x14 : p 3 5) : False := by
  have h0 : p 1 5 := Classical.byContradiction (fun t => c108 h t _x5 _x12 _x14 _x15)
  have h1 : p 2 4 := Classical.byContradiction (fun t => c109 h t _x5 _x12 _x14 _x15)
  have h2 : ¬ p 2 3 := fun t => c87 h h1 t _x14 _x15
  have h3 : ¬ p 1 2 := fun t => c73 h h0 t h1 _x15
  have h4 : p 0 3 := Classical.byContradiction (fun t => c48 h _x5 t h2 _x12)
  have h5 : p 0 1 := Classical.byContradiction (fun t => c14 h _x5 t h3 _x12)
  exact c27 h h4 h5 h0 _x14
theorem c111 (_x12 : ¬ p 2 5) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c101 h t _x14 _x15
  have h1 : p 1 4 := Classical.byContradiction (fun t => c107 h t _x12 _x15 _x14)
  have h2 : ¬ p 1 3 := fun t => c81 h h1 t _x14 _x15
  have h3 : p 0 5 := Classical.byContradiction (fun t => c110 h t _x12 _x15 _x14)
  have h4 : ¬ p 0 1 := fun t => c31 h h3 t h1 _x15
  have h5 : p 1 5 := Classical.byContradiction (fun t => c96 h h3 t h1 _x12 _x14 _x15)
  have h6 : p 0 4 := Classical.byContradiction (fun t => c20 h t h4 h2 h0)
  exact c35 h h3 h6 h1 h5
theorem c112 (_x4 : p 0 4) (_x1 : ¬ p 0 1) (_x9 : p 1 5) (_x5 : p 0 5) (_x12 : p 2 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 0 2 := fun t => c51 h _x4 t _x12 _x15
  have h1 : ¬ p 1 4 := fun t => c35 h _x5 _x4 t _x9
  have h2 : ¬ p 2 4 := fun t => c53 h _x5 _x4 t _x12
  exact c10 h h0 _x1 h1 h2
theorem c116 (_x1 : p 0 1) (_x5 : p 0 5) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c111 h t _x14 _x15)
  have h1 : ¬ p 3 4 := fun t => c101 h t _x14 _x15
  have h2 : ¬ p 1 3 := fun t => c25 h _x5 _x1 t _x14
  have h3 : ¬ p 1 4 := fun t => c31 h _x5 _x1 t _x15
  have h4 : ¬ p 1 2 := fun t => c13 h _x5 _x1 t h0
  have h5 : p 2 3 := Classical.byContradiction (fun t => c62 h h3 h4 t h1)
  have h6 : p 2 4 := Classical.byContradiction (fun t => c64 h h2 h4 t h1)
  exact c87 h h6 h5 _x14 _x15
theorem c117 (_x4 : p 0 4) (_x5 : p 0 5) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c111 h t _x14 _x15)
  have h1 : ¬ p 3 4 := fun t => c101 h t _x14 _x15
  have h2 : ¬ p 0 2 := fun t => c51 h _x4 t h0 _x15
  have h3 : ¬ p 0 3 := fun t => c57 h _x4 t _x14 _x15
  have h4 : ¬ p 2 4 := fun t => c53 h _x5 _x4 t h0
  exact c40 h h3 h2 h4 h1
theorem c118 (_x5 : p 0 5) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c111 h t _x14 _x15)
  have h1 : ¬ p 3 4 := fun t => c101 h t _x14 _x15
  have h2 : ¬ p 0 1 := fun t => c116 h t _x5 _x14 _x15
  have h3 : ¬ p 0 4 := fun t => c117 h t _x5 _x14 _x15
  have h4 : p 1 3 := Classical.byContradiction (fun t => c20 h h3 h2 t h1)
  have h5 : ¬ p 1 2 := fun t => c69 h h4 t h0 _x14
  have h6 : ¬ p 1 4 := fun t => c81 h t h4 _x14 _x15
  have h7 : p 2 3 := Classical.byContradiction (fun t => c62 h h6 h5 t h1)
  have h8 : p 0 3 := Classical.byContradiction (fun t => c22 h t h2 h6 h1)
  exact c47 h _x5 h8 h7 h0
theorem c119 (_x7 : p 1 3) (_x1 : ¬ p 0 1) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c111 h t _x14 _x15)
  have h1 : ¬ p 3 4 := fun t => c101 h t _x14 _x15
  have h2 : ¬ p 1 2 := fun t => c69 h _x7 t h0 _x14
  have h3 : ¬ p 1 4 := fun t => c81 h t _x7 _x14 _x15
  have h4 : p 2 3 := Classical.byContradiction (fun t => c62 h h3 h2 t h1)
  have h5 : p 0 3 := Classical.byContradiction (fun t => c22 h t _x1 h3 h1)
  have h6 : ¬ p 2 4 := fun t => c87 h t h4 _x14 _x15
  have h7 : ¬ p 0 4 := fun t => c57 h t h5 _x14 _x15
  exact c8 h h7 _x1 h2 h6
theorem c120 (_x1 : ¬ p 0 1) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : p 2 5 := Classical.byContradiction (fun t => c111 h t _x14 _x15)
  have h1 : ¬ p 3 4 := fun t => c101 h t _x14 _x15
  have h2 : ¬ p 1 3 := fun t => c119 h t _x1 _x14 _x15
  have h3 : p 0 4 := Classical.byContradiction (fun t => c20 h t _x1 h2 h1)
  have h4 : ¬ p 0 2 := fun t => c51 h h3 t h0 _x15
  have h5 : ¬ p 0 3 := fun t => c57 h h3 t _x14 _x15
  have h6 : p 2 3 := Classical.byContradiction (fun t => c4 h h4 _x1 h2 t)
  have h7 : p 2 4 := Classical.byContradiction (fun t => c40 h h5 h4 t h1)
  exact c87 h h7 h6 _x14 _x15
theorem c121 (_x3 : ¬ p 0 3) (_x7 : ¬ p 1 3) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c120 h t _x14 _x15)
  have h1 : ¬ p 0 5 := fun t => c118 h t _x14 _x15
  have h2 : p 2 5 := Classical.byContradiction (fun t => c111 h t _x14 _x15)
  have h3 : ¬ p 3 4 := fun t => c101 h t _x14 _x15
  have h4 : p 1 5 := Classical.byContradiction (fun t => c30 h h1 _x3 _x7 t)
  have h5 : ¬ p 0 2 := fun t => c15 h t h0 h4 h2
  have h6 : ¬ p 0 4 := fun t => c33 h t h0 h4 _x15
  have h7 : p 2 3 := Classical.byContradiction (fun t => c38 h h6 h5 t h3)
  have h8 : p 2 4 := Classical.byContradiction (fun t => c40 h _x3 h5 t h3)
  exact c87 h h8 h7 _x14 _x15
theorem c122 (_x3 : p 0 3) (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : p 0 1 := Classical.byContradiction (fun t => c120 h t _x14 _x15)
  have h1 : ¬ p 0 5 := fun t => c118 h t _x14 _x15
  have h2 : p 2 5 := Classical.byContradiction (fun t => c111 h t _x14 _x15)
  have h3 : ¬ p 1 5 := fun t => c27 h _x3 h0 t _x14
  have h4 : ¬ p 0 2 := fun t => c45 h _x3 t h2 _x14
  have h5 : ¬ p 0 4 := fun t => c57 h t _x3 _x14 _x15
  have h6 : p 1 2 := Classical.byContradiction (fun t => c18 h h1 h4 t h3)
  have h7 : p 1 4 := Classical.byContradiction (fun t => c36 h h1 h5 t h3)
  exact c75 h h7 h6 h2 _x15
theorem c123 (_x14 : p 3 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 4 := fun t => c101 h t _x14 _x15
  have h1 : p 2 5 := Classical.byContradiction (fun t => c111 h t _x14 _x15)
  have h2 : p 0 1 := Classical.byContradiction (fun t => c120 h t _x14 _x15)
  have h3 : ¬ p 0 3 := fun t => c122 h t _x14 _x15
  have h4 : p 1 3 := Classical.byContradiction (fun t => c121 h h3 t _x14 _x15)
  have h5 : ¬ p 1 2 := fun t => c69 h h4 t h1 _x14
  have h6 : ¬ p 1 4 := fun t => c81 h t h4 _x14 _x15
  have h7 : p 2 3 := Classical.byContradiction (fun t => c62 h h6 h5 t h0)
  have h8 : ¬ p 2 4 := fun t => c87 h t h7 _x14 _x15
  have h9 : ¬ p 0 2 := fun t => c3 h t h2 h4 h7
  exact c40 h h3 h9 h8 h0
theorem c124 (_x8 : ¬ p 1 4) (_x6 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x7 : p 1 3) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 5 := fun t => c123 h t _x15
  have h1 : p 0 4 := Classical.byContradiction (fun t => c12 h t _x2 _x6 _x8)
  have h2 : ¬ p 1 5 := fun t => c33 h h1 _x1 t _x15
  have h3 : ¬ p 3 4 := fun t => c19 h h1 _x1 _x7 t
  exact c84 h h2 _x8 h3 h0
theorem c125 (_x6 : ¬ p 1 2) (_x2 : ¬ p 0 2) (_x12 : p 2 5) (_x7 : p 1 3) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 5 := fun t => c123 h t _x15
  have h1 : p 1 4 := Classical.byContradiction (fun t => c124 h t _x6 _x2 _x7 _x1 _x15)
  have h2 : ¬ p 0 5 := fun t => c31 h t _x1 h1 _x15
  have h3 : p 2 3 := Classical.byContradiction (fun t => c44 h h2 _x2 t h0)
  have h4 : p 1 5 := Classical.byContradiction (fun t => c18 h h2 _x2 _x6 t)
  exact c71 h h4 _x7 h3 _x12
theorem c126 (_x2 : ¬ p 0 2) (_x12 : p 2 5) (_x7 : p 1 3) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 5 := fun t => c123 h t _x15
  have h1 : p 1 2 := Classical.byContradiction (fun t => c125 h t _x2 _x12 _x7 _x1 _x15)
  have h2 : ¬ p 0 5 := fun t => c13 h t _x1 h1 _x12
  have h3 : ¬ p 1 4 := fun t => c75 h t h1 _x12 _x15
  have h4 : p 2 3 := Classical.byContradiction (fun t => c44 h h2 _x2 t h0)
  have h5 : ¬ p 3 4 := fun t => c85 h _x12 h4 t _x15
  have h6 : ¬ p 1 5 := fun t => c71 h t _x7 h4 _x12
  exact c84 h h6 h3 h5 h0
theorem c127 (_x12 : p 2 5) (_x7 : p 1 3) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 5 := fun t => c123 h t _x15
  have h1 : p 0 2 := Classical.byContradiction (fun t => c126 h t _x12 _x7 _x1 _x15)
  have h2 : ¬ p 2 3 := fun t => c3 h h1 _x1 _x7 t
  have h3 : ¬ p 1 5 := fun t => c15 h h1 _x1 t _x12
  have h4 : ¬ p 0 4 := fun t => c51 h t h1 _x12 _x15
  have h5 : p 1 2 := Classical.byContradiction (fun t => c68 h h3 t h2 h0)
  have h6 : ¬ p 0 5 := fun t => c13 h t _x1 h5 _x12
  have h7 : ¬ p 1 4 := fun t => c75 h t h5 _x12 _x15
  exact c36 h h6 h4 h7 h3
theorem c128 (_x6 : p 1 2) (_x2 : p 0 2) (_x7 : p 1 3) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 2 3 := fun t => c3 h _x2 _x1 _x7 t
  have h1 : ¬ p 2 5 := fun t => c127 h t _x7 _x1 _x15
  have h2 : ¬ p 0 3 := fun t => c5 h t _x2 _x6 _x7
  have h3 : p 0 5 := Classical.byContradiction (fun t => c48 h t h2 h0 h1)
  have h4 : ¬ p 1 4 := fun t => c31 h h3 _x1 t _x15
  have h5 : ¬ p 2 4 := fun t => c49 h h3 _x2 t _x15
  have h6 : ¬ p 1 5 := fun t => c17 h h3 _x2 _x6 t
  exact c78 h h6 h4 h5 h1
theorem c129 (_x2 : p 0 2) (_x7 : p 1 3) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 5 := fun t => c123 h t _x15
  have h1 : ¬ p 2 3 := fun t => c3 h _x2 _x1 _x7 t
  have h2 : ¬ p 1 2 := fun t => c128 h t _x2 _x7 _x1 _x15
  have h3 : p 1 5 := Classical.byContradiction (fun t => c68 h t h2 h1 h0)
  have h4 : ¬ p 3 4 := fun t => c79 h h3 _x7 t _x15
  have h5 : ¬ p 0 4 := fun t => c33 h t _x1 h3 _x15
  have h6 : p 1 4 := Classical.byContradiction (fun t => c62 h t h2 h1 h4)
  have h7 : p 0 5 := Classical.byContradiction (fun t => c60 h t h5 h4 h0)
  exact c31 h h7 _x1 h6 _x15
theorem c130 (_x8 : p 1 4) (_x7 : p 1 3) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 5 := fun t => c123 h t _x15
  have h1 : ¬ p 2 5 := fun t => c127 h t _x7 _x1 _x15
  have h2 : ¬ p 0 2 := fun t => c129 h t _x7 _x1 _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c46 h t h2 h1 h0)
  have h4 : ¬ p 0 4 := fun t => c23 h t h3 _x7 _x8
  have h5 : ¬ p 0 5 := fun t => c31 h t _x1 _x8 _x15
  have h6 : ¬ p 3 4 := fun t => c21 h h3 _x1 _x8 t
  exact c60 h h5 h4 h6 h0
theorem c131 (_x7 : p 1 3) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 5 := fun t => c123 h t _x15
  have h1 : ¬ p 2 5 := fun t => c127 h t _x7 _x1 _x15
  have h2 : ¬ p 0 2 := fun t => c129 h t _x7 _x1 _x15
  have h3 : p 0 3 := Classical.byContradiction (fun t => c46 h t h2 h1 h0)
  have h4 : ¬ p 1 4 := fun t => c130 h t _x7 _x1 _x15
  have h5 : p 1 2 := Classical.byContradiction (fun t => c124 h h4 t h2 _x7 _x1 _x15)
  have h6 : ¬ p 2 3 := fun t => c1 h h3 _x1 h5 t
  have h7 : p 0 5 := Classical.byContradiction (fun t => c44 h t h2 h6 h0)
  have h8 : ¬ p 3 4 := fun t => c55 h h7 h3 t _x15
  have h9 : ¬ p 1 5 := fun t => c29 h h7 h3 _x7 t
  exact c84 h h9 h4 h8 h0
theorem c132 (_x5 : p 0 5) (_x6 : p 1 2) (_x2 : ¬ p 0 2) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c131 h t _x1 _x15
  have h1 : ¬ p 3 5 := fun t => c123 h t _x15
  have h2 : ¬ p 2 5 := fun t => c13 h _x5 _x1 _x6 t
  have h3 : p 0 3 := Classical.byContradiction (fun t => c46 h t _x2 h2 h1)
  have h4 : ¬ p 2 3 := fun t => c1 h h3 _x1 _x6 t
  have h5 : ¬ p 3 4 := fun t => c55 h _x5 h3 t _x15
  have h6 : p 1 5 := Classical.byContradiction (fun t => c72 h t h0 h4 h2)
  have h7 : p 0 4 := Classical.byContradiction (fun t => c38 h t _x2 h4 h5)
  exact c33 h h7 _x1 h6 _x15
theorem c133 (_x6 : p 1 2) (_x2 : ¬ p 0 2) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c131 h t _x1 _x15
  have h1 : ¬ p 3 5 := fun t => c123 h t _x15
  have h2 : ¬ p 0 5 := fun t => c132 h t _x6 _x2 _x1 _x15
  have h3 : p 2 3 := Classical.byContradiction (fun t => c44 h h2 _x2 t h1)
  have h4 : ¬ p 0 3 := fun t => c1 h t _x1 _x6 h3
  have h5 : p 2 5 := Classical.byContradiction (fun t => c46 h h4 _x2 t h1)
  have h6 : p 1 5 := Classical.byContradiction (fun t => c30 h h2 h4 h0 t)
  have h7 : ¬ p 3 4 := fun t => c85 h h5 h3 t _x15
  have h8 : ¬ p 2 4 := fun t => c73 h h6 _x6 t _x15
  exact c40 h h4 _x2 h8 h7
theorem c134 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 5 := fun t => c123 h t _x15
  have h1 : ¬ p 1 3 := fun t => c131 h t _x1 _x15
  have h2 : ¬ p 1 2 := fun t => c133 h t _x2 _x1 _x15
  have h3 : p 2 5 := Classical.byContradiction (fun t => c70 h h1 h2 t h0)
  have h4 : p 2 3 := Classical.byContradiction (fun t => c44 h _x5 _x2 t h0)
  have h5 : p 1 5 := Classical.byContradiction (fun t => c18 h _x5 _x2 h2 t)
  have h6 : ¬ p 3 4 := fun t => c85 h h3 h4 t _x15
  have h7 : ¬ p 0 4 := fun t => c33 h t _x1 h5 _x15
  exact c60 h _x5 h7 h6 h0
theorem c135 (_x2 : ¬ p 0 2) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 1 3 := fun t => c131 h t _x1 _x15
  have h1 : ¬ p 3 5 := fun t => c123 h t _x15
  have h2 : ¬ p 1 2 := fun t => c133 h t _x2 _x1 _x15
  have h3 : p 2 5 := Classical.byContradiction (fun t => c70 h h0 h2 t h1)
  have h4 : p 0 3 := Classical.byContradiction (fun t => c6 h t _x2 h2 h0)
  have h5 : p 0 5 := Classical.byContradiction (fun t => c134 h t _x2 _x1 _x15)
  have h6 : ¬ p 1 4 := fun t => c31 h h5 _x1 t _x15
  have h7 : ¬ p 3 4 := fun t => c55 h h5 h4 t _x15
  have h8 : ¬ p 2 3 := fun t => c47 h h5 h4 t h3
  exact c62 h h6 h2 h8 h7
theorem c136 (_x6 : ¬ p 1 2) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c135 h t _x1 _x15)
  have h1 : ¬ p 1 3 := fun t => c131 h t _x1 _x15
  have h2 : ¬ p 3 5 := fun t => c123 h t _x15
  have h3 : p 2 5 := Classical.byContradiction (fun t => c70 h h1 _x6 t h2)
  have h4 : ¬ p 1 5 := fun t => c15 h h0 _x1 t h3
  have h5 : ¬ p 0 4 := fun t => c51 h t h0 h3 _x15
  have h6 : p 2 3 := Classical.byContradiction (fun t => c68 h h4 _x6 t h2)
  have h7 : ¬ p 3 4 := fun t => c85 h h3 h6 t _x15
  have h8 : p 1 4 := Classical.byContradiction (fun t => c84 h h4 t h7 h2)
  have h9 : p 0 5 := Classical.byContradiction (fun t => c60 h t h5 h7 h2)
  exact c31 h h9 _x1 h8 _x15
theorem c137 (_x5 : p 0 5) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : p 1 2 := Classical.byContradiction (fun t => c136 h t _x1 _x15)
  have h1 : p 0 2 := Classical.byContradiction (fun t => c135 h t _x1 _x15)
  have h2 : ¬ p 1 4 := fun t => c31 h _x5 _x1 t _x15
  have h3 : ¬ p 2 5 := fun t => c13 h _x5 _x1 h0 t
  have h4 : ¬ p 2 4 := fun t => c49 h _x5 h1 t _x15
  have h5 : ¬ p 1 5 := fun t => c17 h _x5 h1 h0 t
  exact c78 h h5 h2 h4 h3
theorem c138 (_x9 : ¬ p 1 5) (_x12 : ¬ p 2 5) (_x5 : ¬ p 0 5) (_x6 : p 1 2) (_x7 : ¬ p 1 3) (_x1 : p 0 1) : False := by
  have h0 : p 2 3 := Classical.byContradiction (fun t => c72 h _x9 _x7 t _x12)
  have h1 : p 0 3 := Classical.byContradiction (fun t => c30 h _x5 t _x7 _x9)
  exact c1 h h1 _x1 _x6 h0
theorem c139 (_x12 : ¬ p 2 5) (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 0 5 := fun t => c137 h t _x1 _x15
  have h1 : p 1 2 := Classical.byContradiction (fun t => c136 h t _x1 _x15)
  have h2 : ¬ p 1 3 := fun t => c131 h t _x1 _x15
  have h3 : p 1 5 := Classical.byContradiction (fun t => c138 h t _x12 h0 h1 h2 _x1)
  have h4 : ¬ p 0 4 := fun t => c33 h t _x1 h3 _x15
  have h5 : ¬ p 2 4 := fun t => c73 h h3 h1 t _x15
  exact c54 h h0 h4 h5 _x12
theorem c140 (_x1 : p 0 1) (_x15 : p 4 5) : False := by
  have h0 : p 0 2 := Classical.byContradiction (fun t => c135 h t _x1 _x15)
  have h1 : p 1 2 := Classical.byContradiction (fun t => c136 h t _x1 _x15)
  have h2 : ¬ p 0 5 := fun t => c137 h t _x1 _x15
  have h3 : p 2 5 := Classical.byContradiction (fun t => c139 h t _x1 _x15)
  have h4 : ¬ p 1 4 := fun t => c75 h t h1 h3 _x15
  have h5 : ¬ p 1 5 := fun t => c15 h h0 _x1 t h3
  have h6 : ¬ p 0 4 := fun t => c51 h t h0 h3 _x15
  exact c36 h h2 h6 h4 h5
theorem c141 (_x9 : ¬ p 1 5) (_x8 : ¬ p 1 4) (_x12 : p 2 5) (_x5 : ¬ p 0 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 5 := fun t => c123 h t _x15
  have h1 : p 3 4 := Classical.byContradiction (fun t => c84 h _x9 _x8 t h0)
  have h2 : p 0 4 := Classical.byContradiction (fun t => c36 h _x5 t _x8 _x9)
  have h3 : ¬ p 2 3 := fun t => c85 h _x12 t h1 _x15
  have h4 : ¬ p 0 2 := fun t => c51 h h2 t _x12 _x15
  exact c44 h _x5 h4 h3 h0
theorem c142 (_x12 : p 2 5) (_x5 : ¬ p 0 5) (_x6 : p 1 2) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 3 5 := fun t => c123 h t _x15
  have h1 : ¬ p 0 1 := fun t => c140 h t _x15
  have h2 : p 1 3 := Classical.byContradiction (fun t => c26 h _x5 h1 t h0)
  have h3 : ¬ p 1 4 := fun t => c75 h t _x6 _x12 _x15
  have h4 : p 1 5 := Classical.byContradiction (fun t => c141 h t h3 _x12 _x5 _x15)
  have h5 : ¬ p 3 4 := fun t => c79 h h4 h2 t _x15
  have h6 : ¬ p 2 3 := fun t => c71 h h4 h2 t _x12
  have h7 : p 0 4 := Classical.byContradiction (fun t => c60 h _x5 t h5 h0)
  have h8 : p 0 2 := Classical.byContradiction (fun t => c44 h _x5 t h6 h0)
  exact c51 h h7 h8 _x12 _x15
theorem c143 (_x9 : p 1 5) (_x5 : ¬ p 0 5) (_x6 : p 1 2) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 2 5 := fun t => c142 h t _x5 _x6 _x15
  have h1 : ¬ p 3 5 := fun t => c123 h t _x15
  have h2 : ¬ p 0 1 := fun t => c140 h t _x15
  have h3 : p 1 3 := Classical.byContradiction (fun t => c26 h _x5 h2 t h1)
  have h4 : ¬ p 3 4 := fun t => c79 h _x9 h3 t _x15
  have h5 : ¬ p 2 4 := fun t => c73 h _x9 _x6 t _x15
  exact c90 h h0 h5 h4 h1
theorem c144 (_x5 : ¬ p 0 5) (_x6 : p 1 2) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 0 1 := fun t => c140 h t _x15
  have h1 : ¬ p 3 5 := fun t => c123 h t _x15
  have h2 : p 1 3 := Classical.byContradiction (fun t => c26 h _x5 h0 t h1)
  have h3 : ¬ p 2 5 := fun t => c142 h t _x5 _x6 _x15
  have h4 : ¬ p 1 5 := fun t => c143 h t _x5 _x6 _x15
  have h5 : p 0 3 := Classical.byContradiction (fun t => c28 h t h0 h4 h1)
  have h6 : p 0 2 := Classical.byContradiction (fun t => c16 h t h0 h4 h3)
  exact c5 h h5 h6 _x6 h2
theorem c145 (_x9 : ¬ p 1 5) (_x12 : ¬ p 2 5) (_x5 : p 0 5) (_x15 : p 4 5) : False := by
  have h0 : ¬ p 0 1 := fun t => c140 h t _x15
  have h1 : ¬ p 3 5 := fun t => c123 h t _x15
  have h2 : p 0 3 := Classical.byContradiction (fun t => c28 h t h0 _x9 h1)
  have h3 : p 0 2 := Classical.byContradiction (fun t => c16 h t h0 _x9 _x12)
  have h4 : ¬ p 3 4 := fun t => c55 h _x5 h2 t _x15
  have h5 : ¬ p 2 4 := fun t => c49 h _x5 h3 t _x15
  exact c90 h _x12 h5 h4 h1
theorem c146 (_x12 : ¬ p 2 5) (_x6 : p 1 2) (_x15 : p 4 5) : False := by
  have h0 : p 0 5 := Classical.byContradiction (fun t => c144 h t _x6 _x15)
  have h1 : ¬ p 3 5 := fun t => c123 h t _x15
  have h2 : p 1 5 := Classical.byContradiction (fun t => c145 h t _x12 h0 _x15)
  have h3 : ¬ p 2 4 := fun t => c73 h h2 _x6 t _x15
  have h4 : ¬ p 0 2 := fun t => c17 h h0 t _x6 h2
  have h5 : p 3 4 := Classical.byContradiction (fun t => c90 h _x12 h3 t h1)
  have h6 : p 0 3 := Classical.byContradiction (fun t => c46 h t h4 _x12 h1)
  exact c55 h h0 h6 h5 _x15
end A5.FourRam
