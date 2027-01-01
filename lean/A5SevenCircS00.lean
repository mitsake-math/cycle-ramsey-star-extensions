import A5SevenCircDefs
namespace A5.SevenCirc
variable {p:P} (h:Bad p)
include h
theorem c1 (_x4 : p 0 4) (_x1 : p 0 1) (_x7 : p 1 2) (_x12 : p 2 3) (_x16 : p 3 4) : False := by
  exact (h.ban5 0 1 2 3 4 (by decide)).1 _x4 _x1 _x7 _x12 _x16
theorem c2 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 0 1 2 3 4 (by decide)).2 _x4 _x1 _x7 _x12 _x16
theorem c3 (_x3 : p 0 3) (_x1 : p 0 1) (_x7 : p 1 2) (_x13 : p 2 4) (_x16 : p 3 4) : False := by
  exact (h.ban5 0 1 2 4 3 (by decide)).1 _x3 _x1 _x7 _x13 _x16
theorem c4 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 0 1 2 4 3 (by decide)).2 _x3 _x1 _x7 _x13 _x16
theorem c5 (_x4 : p 0 4) (_x1 : p 0 1) (_x8 : p 1 3) (_x12 : p 2 3) (_x13 : p 2 4) : False := by
  exact (h.ban5 0 1 3 2 4 (by decide)).1 _x4 _x1 _x8 _x12 _x13
theorem c6 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban5 0 1 3 2 4 (by decide)).2 _x4 _x1 _x8 _x12 _x13
theorem c7 (_x2 : p 0 2) (_x1 : p 0 1) (_x8 : p 1 3) (_x16 : p 3 4) (_x13 : p 2 4) : False := by
  exact (h.ban5 0 1 3 4 2 (by decide)).1 _x2 _x1 _x8 _x16 _x13
theorem c8 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban5 0 1 3 4 2 (by decide)).2 _x2 _x1 _x8 _x16 _x13
theorem c9 (_x3 : p 0 3) (_x1 : p 0 1) (_x9 : p 1 4) (_x13 : p 2 4) (_x12 : p 2 3) : False := by
  exact (h.ban5 0 1 4 2 3 (by decide)).1 _x3 _x1 _x9 _x13 _x12
theorem c10 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x13 : ¬ p 2 4) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban5 0 1 4 2 3 (by decide)).2 _x3 _x1 _x9 _x13 _x12
theorem c11 (_x2 : p 0 2) (_x1 : p 0 1) (_x9 : p 1 4) (_x16 : p 3 4) (_x12 : p 2 3) : False := by
  exact (h.ban5 0 1 4 3 2 (by decide)).1 _x2 _x1 _x9 _x16 _x12
theorem c12 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x16 : ¬ p 3 4) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban5 0 1 4 3 2 (by decide)).2 _x2 _x1 _x9 _x16 _x12
theorem c13 (_x4 : p 0 4) (_x2 : p 0 2) (_x7 : p 1 2) (_x8 : p 1 3) (_x16 : p 3 4) : False := by
  exact (h.ban5 0 2 1 3 4 (by decide)).1 _x4 _x2 _x7 _x8 _x16
theorem c14 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x8 : ¬ p 1 3) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 0 2 1 3 4 (by decide)).2 _x4 _x2 _x7 _x8 _x16
theorem c15 (_x3 : p 0 3) (_x2 : p 0 2) (_x7 : p 1 2) (_x9 : p 1 4) (_x16 : p 3 4) : False := by
  exact (h.ban5 0 2 1 4 3 (by decide)).1 _x3 _x2 _x7 _x9 _x16
theorem c16 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x9 : ¬ p 1 4) (_x16 : ¬ p 3 4) : False := by
  exact (h.ban5 0 2 1 4 3 (by decide)).2 _x3 _x2 _x7 _x9 _x16
theorem c17 (_x4 : p 0 4) (_x2 : p 0 2) (_x12 : p 2 3) (_x8 : p 1 3) (_x9 : p 1 4) : False := by
  exact (h.ban5 0 2 3 1 4 (by decide)).1 _x4 _x2 _x12 _x8 _x9
theorem c18 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x8 : ¬ p 1 3) (_x9 : ¬ p 1 4) : False := by
  exact (h.ban5 0 2 3 1 4 (by decide)).2 _x4 _x2 _x12 _x8 _x9
theorem c19 (_x3 : p 0 3) (_x2 : p 0 2) (_x13 : p 2 4) (_x9 : p 1 4) (_x8 : p 1 3) : False := by
  exact (h.ban5 0 2 4 1 3 (by decide)).1 _x3 _x2 _x13 _x9 _x8
theorem c20 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x9 : ¬ p 1 4) (_x8 : ¬ p 1 3) : False := by
  exact (h.ban5 0 2 4 1 3 (by decide)).2 _x3 _x2 _x13 _x9 _x8
theorem c21 (_x4 : p 0 4) (_x3 : p 0 3) (_x8 : p 1 3) (_x7 : p 1 2) (_x13 : p 2 4) : False := by
  exact (h.ban5 0 3 1 2 4 (by decide)).1 _x4 _x3 _x8 _x7 _x13
theorem c22 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban5 0 3 1 2 4 (by decide)).2 _x4 _x3 _x8 _x7 _x13
theorem c23 (_x4 : p 0 4) (_x3 : p 0 3) (_x12 : p 2 3) (_x7 : p 1 2) (_x9 : p 1 4) : False := by
  exact (h.ban5 0 3 2 1 4 (by decide)).1 _x4 _x3 _x12 _x7 _x9
theorem c24 (_x4 : ¬ p 0 4) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x7 : ¬ p 1 2) (_x9 : ¬ p 1 4) : False := by
  exact (h.ban5 0 3 2 1 4 (by decide)).2 _x4 _x3 _x12 _x7 _x9
theorem c25 (_x5 : p 0 5) (_x1 : p 0 1) (_x7 : p 1 2) (_x12 : p 2 3) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 1 2 3 5 (by decide)).1 _x5 _x1 _x7 _x12 _x17
theorem c26 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 1 2 3 5 (by decide)).2 _x5 _x1 _x7 _x12 _x17
theorem c27 (_x3 : p 0 3) (_x1 : p 0 1) (_x7 : p 1 2) (_x14 : p 2 5) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 1 2 5 3 (by decide)).1 _x3 _x1 _x7 _x14 _x17
theorem c28 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 1 2 5 3 (by decide)).2 _x3 _x1 _x7 _x14 _x17
theorem c29 (_x5 : p 0 5) (_x1 : p 0 1) (_x8 : p 1 3) (_x12 : p 2 3) (_x14 : p 2 5) : False := by
  exact (h.ban5 0 1 3 2 5 (by decide)).1 _x5 _x1 _x8 _x12 _x14
theorem c30 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 0 1 3 2 5 (by decide)).2 _x5 _x1 _x8 _x12 _x14
theorem c31 (_x2 : p 0 2) (_x1 : p 0 1) (_x8 : p 1 3) (_x17 : p 3 5) (_x14 : p 2 5) : False := by
  exact (h.ban5 0 1 3 5 2 (by decide)).1 _x2 _x1 _x8 _x17 _x14
theorem c32 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 0 1 3 5 2 (by decide)).2 _x2 _x1 _x8 _x17 _x14
theorem c33 (_x3 : p 0 3) (_x1 : p 0 1) (_x10 : p 1 5) (_x14 : p 2 5) (_x12 : p 2 3) : False := by
  exact (h.ban5 0 1 5 2 3 (by decide)).1 _x3 _x1 _x10 _x14 _x12
theorem c34 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban5 0 1 5 2 3 (by decide)).2 _x3 _x1 _x10 _x14 _x12
theorem c35 (_x2 : p 0 2) (_x1 : p 0 1) (_x10 : p 1 5) (_x17 : p 3 5) (_x12 : p 2 3) : False := by
  exact (h.ban5 0 1 5 3 2 (by decide)).1 _x2 _x1 _x10 _x17 _x12
theorem c36 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban5 0 1 5 3 2 (by decide)).2 _x2 _x1 _x10 _x17 _x12
theorem c37 (_x5 : p 0 5) (_x2 : p 0 2) (_x7 : p 1 2) (_x8 : p 1 3) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 2 1 3 5 (by decide)).1 _x5 _x2 _x7 _x8 _x17
theorem c38 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x8 : ¬ p 1 3) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 2 1 3 5 (by decide)).2 _x5 _x2 _x7 _x8 _x17
theorem c39 (_x3 : p 0 3) (_x2 : p 0 2) (_x7 : p 1 2) (_x10 : p 1 5) (_x17 : p 3 5) : False := by
  exact (h.ban5 0 2 1 5 3 (by decide)).1 _x3 _x2 _x7 _x10 _x17
theorem c40 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) (_x17 : ¬ p 3 5) : False := by
  exact (h.ban5 0 2 1 5 3 (by decide)).2 _x3 _x2 _x7 _x10 _x17
theorem c41 (_x5 : p 0 5) (_x2 : p 0 2) (_x12 : p 2 3) (_x8 : p 1 3) (_x10 : p 1 5) : False := by
  exact (h.ban5 0 2 3 1 5 (by decide)).1 _x5 _x2 _x12 _x8 _x10
theorem c42 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x8 : ¬ p 1 3) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban5 0 2 3 1 5 (by decide)).2 _x5 _x2 _x12 _x8 _x10
theorem c43 (_x3 : p 0 3) (_x2 : p 0 2) (_x14 : p 2 5) (_x10 : p 1 5) (_x8 : p 1 3) : False := by
  exact (h.ban5 0 2 5 1 3 (by decide)).1 _x3 _x2 _x14 _x10 _x8
theorem c44 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x10 : ¬ p 1 5) (_x8 : ¬ p 1 3) : False := by
  exact (h.ban5 0 2 5 1 3 (by decide)).2 _x3 _x2 _x14 _x10 _x8
theorem c45 (_x5 : p 0 5) (_x3 : p 0 3) (_x8 : p 1 3) (_x7 : p 1 2) (_x14 : p 2 5) : False := by
  exact (h.ban5 0 3 1 2 5 (by decide)).1 _x5 _x3 _x8 _x7 _x14
theorem c46 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 0 3 1 2 5 (by decide)).2 _x5 _x3 _x8 _x7 _x14
theorem c47 (_x5 : p 0 5) (_x3 : p 0 3) (_x12 : p 2 3) (_x7 : p 1 2) (_x10 : p 1 5) : False := by
  exact (h.ban5 0 3 2 1 5 (by decide)).1 _x5 _x3 _x12 _x7 _x10
theorem c48 (_x5 : ¬ p 0 5) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban5 0 3 2 1 5 (by decide)).2 _x5 _x3 _x12 _x7 _x10
theorem c49 (_x6 : p 0 6) (_x1 : p 0 1) (_x7 : p 1 2) (_x12 : p 2 3) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 1 2 3 6 (by decide)).1 _x6 _x1 _x7 _x12 _x18
theorem c50 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x12 : ¬ p 2 3) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 1 2 3 6 (by decide)).2 _x6 _x1 _x7 _x12 _x18
theorem c51 (_x3 : p 0 3) (_x1 : p 0 1) (_x7 : p 1 2) (_x15 : p 2 6) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 1 2 6 3 (by decide)).1 _x3 _x1 _x7 _x15 _x18
theorem c52 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 1 2 6 3 (by decide)).2 _x3 _x1 _x7 _x15 _x18
theorem c53 (_x6 : p 0 6) (_x1 : p 0 1) (_x8 : p 1 3) (_x12 : p 2 3) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 1 3 2 6 (by decide)).1 _x6 _x1 _x8 _x12 _x15
theorem c54 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x12 : ¬ p 2 3) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 1 3 2 6 (by decide)).2 _x6 _x1 _x8 _x12 _x15
theorem c55 (_x2 : p 0 2) (_x1 : p 0 1) (_x8 : p 1 3) (_x18 : p 3 6) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 1 3 6 2 (by decide)).1 _x2 _x1 _x8 _x18 _x15
theorem c56 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 1 3 6 2 (by decide)).2 _x2 _x1 _x8 _x18 _x15
theorem c57 (_x3 : p 0 3) (_x1 : p 0 1) (_x11 : p 1 6) (_x15 : p 2 6) (_x12 : p 2 3) : False := by
  exact (h.ban5 0 1 6 2 3 (by decide)).1 _x3 _x1 _x11 _x15 _x12
theorem c58 (_x3 : ¬ p 0 3) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x15 : ¬ p 2 6) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban5 0 1 6 2 3 (by decide)).2 _x3 _x1 _x11 _x15 _x12
theorem c59 (_x2 : p 0 2) (_x1 : p 0 1) (_x11 : p 1 6) (_x18 : p 3 6) (_x12 : p 2 3) : False := by
  exact (h.ban5 0 1 6 3 2 (by decide)).1 _x2 _x1 _x11 _x18 _x12
theorem c60 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x18 : ¬ p 3 6) (_x12 : ¬ p 2 3) : False := by
  exact (h.ban5 0 1 6 3 2 (by decide)).2 _x2 _x1 _x11 _x18 _x12
theorem c61 (_x6 : p 0 6) (_x2 : p 0 2) (_x7 : p 1 2) (_x8 : p 1 3) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 2 1 3 6 (by decide)).1 _x6 _x2 _x7 _x8 _x18
theorem c62 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x8 : ¬ p 1 3) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 2 1 3 6 (by decide)).2 _x6 _x2 _x7 _x8 _x18
theorem c63 (_x3 : p 0 3) (_x2 : p 0 2) (_x7 : p 1 2) (_x11 : p 1 6) (_x18 : p 3 6) : False := by
  exact (h.ban5 0 2 1 6 3 (by decide)).1 _x3 _x2 _x7 _x11 _x18
theorem c64 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) (_x18 : ¬ p 3 6) : False := by
  exact (h.ban5 0 2 1 6 3 (by decide)).2 _x3 _x2 _x7 _x11 _x18
theorem c65 (_x6 : p 0 6) (_x2 : p 0 2) (_x12 : p 2 3) (_x8 : p 1 3) (_x11 : p 1 6) : False := by
  exact (h.ban5 0 2 3 1 6 (by decide)).1 _x6 _x2 _x12 _x8 _x11
theorem c66 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x12 : ¬ p 2 3) (_x8 : ¬ p 1 3) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban5 0 2 3 1 6 (by decide)).2 _x6 _x2 _x12 _x8 _x11
theorem c67 (_x3 : p 0 3) (_x2 : p 0 2) (_x15 : p 2 6) (_x11 : p 1 6) (_x8 : p 1 3) : False := by
  exact (h.ban5 0 2 6 1 3 (by decide)).1 _x3 _x2 _x15 _x11 _x8
theorem c68 (_x3 : ¬ p 0 3) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x11 : ¬ p 1 6) (_x8 : ¬ p 1 3) : False := by
  exact (h.ban5 0 2 6 1 3 (by decide)).2 _x3 _x2 _x15 _x11 _x8
theorem c69 (_x6 : p 0 6) (_x3 : p 0 3) (_x8 : p 1 3) (_x7 : p 1 2) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 3 1 2 6 (by decide)).1 _x6 _x3 _x8 _x7 _x15
theorem c70 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x8 : ¬ p 1 3) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 3 1 2 6 (by decide)).2 _x6 _x3 _x8 _x7 _x15
theorem c71 (_x6 : p 0 6) (_x3 : p 0 3) (_x12 : p 2 3) (_x7 : p 1 2) (_x11 : p 1 6) : False := by
  exact (h.ban5 0 3 2 1 6 (by decide)).1 _x6 _x3 _x12 _x7 _x11
theorem c72 (_x6 : ¬ p 0 6) (_x3 : ¬ p 0 3) (_x12 : ¬ p 2 3) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban5 0 3 2 1 6 (by decide)).2 _x6 _x3 _x12 _x7 _x11
theorem c74 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 1 2 4 5 (by decide)).2 _x5 _x1 _x7 _x13 _x19
theorem c75 (_x4 : p 0 4) (_x1 : p 0 1) (_x7 : p 1 2) (_x14 : p 2 5) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 1 2 5 4 (by decide)).1 _x4 _x1 _x7 _x14 _x19
theorem c76 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 1 2 5 4 (by decide)).2 _x4 _x1 _x7 _x14 _x19
theorem c77 (_x5 : p 0 5) (_x1 : p 0 1) (_x9 : p 1 4) (_x13 : p 2 4) (_x14 : p 2 5) : False := by
  exact (h.ban5 0 1 4 2 5 (by decide)).1 _x5 _x1 _x9 _x13 _x14
theorem c78 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x13 : ¬ p 2 4) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 0 1 4 2 5 (by decide)).2 _x5 _x1 _x9 _x13 _x14
theorem c79 (_x2 : p 0 2) (_x1 : p 0 1) (_x9 : p 1 4) (_x19 : p 4 5) (_x14 : p 2 5) : False := by
  exact (h.ban5 0 1 4 5 2 (by decide)).1 _x2 _x1 _x9 _x19 _x14
theorem c80 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 0 1 4 5 2 (by decide)).2 _x2 _x1 _x9 _x19 _x14
theorem c81 (_x4 : p 0 4) (_x1 : p 0 1) (_x10 : p 1 5) (_x14 : p 2 5) (_x13 : p 2 4) : False := by
  exact (h.ban5 0 1 5 2 4 (by decide)).1 _x4 _x1 _x10 _x14 _x13
theorem c82 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban5 0 1 5 2 4 (by decide)).2 _x4 _x1 _x10 _x14 _x13
theorem c83 (_x2 : p 0 2) (_x1 : p 0 1) (_x10 : p 1 5) (_x19 : p 4 5) (_x13 : p 2 4) : False := by
  exact (h.ban5 0 1 5 4 2 (by decide)).1 _x2 _x1 _x10 _x19 _x13
theorem c84 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban5 0 1 5 4 2 (by decide)).2 _x2 _x1 _x10 _x19 _x13
theorem c85 (_x5 : p 0 5) (_x2 : p 0 2) (_x7 : p 1 2) (_x9 : p 1 4) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 2 1 4 5 (by decide)).1 _x5 _x2 _x7 _x9 _x19
theorem c86 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x9 : ¬ p 1 4) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 2 1 4 5 (by decide)).2 _x5 _x2 _x7 _x9 _x19
theorem c87 (_x4 : p 0 4) (_x2 : p 0 2) (_x7 : p 1 2) (_x10 : p 1 5) (_x19 : p 4 5) : False := by
  exact (h.ban5 0 2 1 5 4 (by decide)).1 _x4 _x2 _x7 _x10 _x19
theorem c88 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) (_x19 : ¬ p 4 5) : False := by
  exact (h.ban5 0 2 1 5 4 (by decide)).2 _x4 _x2 _x7 _x10 _x19
theorem c89 (_x5 : p 0 5) (_x2 : p 0 2) (_x13 : p 2 4) (_x9 : p 1 4) (_x10 : p 1 5) : False := by
  exact (h.ban5 0 2 4 1 5 (by decide)).1 _x5 _x2 _x13 _x9 _x10
theorem c90 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x9 : ¬ p 1 4) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban5 0 2 4 1 5 (by decide)).2 _x5 _x2 _x13 _x9 _x10
theorem c91 (_x4 : p 0 4) (_x2 : p 0 2) (_x14 : p 2 5) (_x10 : p 1 5) (_x9 : p 1 4) : False := by
  exact (h.ban5 0 2 5 1 4 (by decide)).1 _x4 _x2 _x14 _x10 _x9
theorem c92 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x10 : ¬ p 1 5) (_x9 : ¬ p 1 4) : False := by
  exact (h.ban5 0 2 5 1 4 (by decide)).2 _x4 _x2 _x14 _x10 _x9
theorem c93 (_x5 : p 0 5) (_x4 : p 0 4) (_x9 : p 1 4) (_x7 : p 1 2) (_x14 : p 2 5) : False := by
  exact (h.ban5 0 4 1 2 5 (by decide)).1 _x5 _x4 _x9 _x7 _x14
theorem c94 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 0 4 1 2 5 (by decide)).2 _x5 _x4 _x9 _x7 _x14
theorem c95 (_x5 : p 0 5) (_x4 : p 0 4) (_x13 : p 2 4) (_x7 : p 1 2) (_x10 : p 1 5) : False := by
  exact (h.ban5 0 4 2 1 5 (by decide)).1 _x5 _x4 _x13 _x7 _x10
theorem c96 (_x5 : ¬ p 0 5) (_x4 : ¬ p 0 4) (_x13 : ¬ p 2 4) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban5 0 4 2 1 5 (by decide)).2 _x5 _x4 _x13 _x7 _x10
theorem c97 (_x6 : p 0 6) (_x1 : p 0 1) (_x7 : p 1 2) (_x13 : p 2 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 1 2 4 6 (by decide)).1 _x6 _x1 _x7 _x13 _x20
theorem c98 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x13 : ¬ p 2 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 1 2 4 6 (by decide)).2 _x6 _x1 _x7 _x13 _x20
theorem c99 (_x4 : p 0 4) (_x1 : p 0 1) (_x7 : p 1 2) (_x15 : p 2 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 1 2 6 4 (by decide)).1 _x4 _x1 _x7 _x15 _x20
theorem c100 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 1 2 6 4 (by decide)).2 _x4 _x1 _x7 _x15 _x20
theorem c101 (_x6 : p 0 6) (_x1 : p 0 1) (_x9 : p 1 4) (_x13 : p 2 4) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 1 4 2 6 (by decide)).1 _x6 _x1 _x9 _x13 _x15
theorem c102 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x13 : ¬ p 2 4) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 1 4 2 6 (by decide)).2 _x6 _x1 _x9 _x13 _x15
theorem c103 (_x2 : p 0 2) (_x1 : p 0 1) (_x9 : p 1 4) (_x20 : p 4 6) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 1 4 6 2 (by decide)).1 _x2 _x1 _x9 _x20 _x15
theorem c104 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 1 4 6 2 (by decide)).2 _x2 _x1 _x9 _x20 _x15
theorem c105 (_x4 : p 0 4) (_x1 : p 0 1) (_x11 : p 1 6) (_x15 : p 2 6) (_x13 : p 2 4) : False := by
  exact (h.ban5 0 1 6 2 4 (by decide)).1 _x4 _x1 _x11 _x15 _x13
theorem c106 (_x4 : ¬ p 0 4) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x15 : ¬ p 2 6) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban5 0 1 6 2 4 (by decide)).2 _x4 _x1 _x11 _x15 _x13
theorem c107 (_x2 : p 0 2) (_x1 : p 0 1) (_x11 : p 1 6) (_x20 : p 4 6) (_x13 : p 2 4) : False := by
  exact (h.ban5 0 1 6 4 2 (by decide)).1 _x2 _x1 _x11 _x20 _x13
theorem c108 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x20 : ¬ p 4 6) (_x13 : ¬ p 2 4) : False := by
  exact (h.ban5 0 1 6 4 2 (by decide)).2 _x2 _x1 _x11 _x20 _x13
theorem c109 (_x6 : p 0 6) (_x2 : p 0 2) (_x7 : p 1 2) (_x9 : p 1 4) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 2 1 4 6 (by decide)).1 _x6 _x2 _x7 _x9 _x20
theorem c110 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x9 : ¬ p 1 4) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 2 1 4 6 (by decide)).2 _x6 _x2 _x7 _x9 _x20
theorem c111 (_x4 : p 0 4) (_x2 : p 0 2) (_x7 : p 1 2) (_x11 : p 1 6) (_x20 : p 4 6) : False := by
  exact (h.ban5 0 2 1 6 4 (by decide)).1 _x4 _x2 _x7 _x11 _x20
theorem c112 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) (_x20 : ¬ p 4 6) : False := by
  exact (h.ban5 0 2 1 6 4 (by decide)).2 _x4 _x2 _x7 _x11 _x20
theorem c113 (_x6 : p 0 6) (_x2 : p 0 2) (_x13 : p 2 4) (_x9 : p 1 4) (_x11 : p 1 6) : False := by
  exact (h.ban5 0 2 4 1 6 (by decide)).1 _x6 _x2 _x13 _x9 _x11
theorem c114 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x13 : ¬ p 2 4) (_x9 : ¬ p 1 4) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban5 0 2 4 1 6 (by decide)).2 _x6 _x2 _x13 _x9 _x11
theorem c115 (_x4 : p 0 4) (_x2 : p 0 2) (_x15 : p 2 6) (_x11 : p 1 6) (_x9 : p 1 4) : False := by
  exact (h.ban5 0 2 6 1 4 (by decide)).1 _x4 _x2 _x15 _x11 _x9
theorem c116 (_x4 : ¬ p 0 4) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x11 : ¬ p 1 6) (_x9 : ¬ p 1 4) : False := by
  exact (h.ban5 0 2 6 1 4 (by decide)).2 _x4 _x2 _x15 _x11 _x9
theorem c117 (_x6 : p 0 6) (_x4 : p 0 4) (_x9 : p 1 4) (_x7 : p 1 2) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 4 1 2 6 (by decide)).1 _x6 _x4 _x9 _x7 _x15
theorem c118 (_x6 : ¬ p 0 6) (_x4 : ¬ p 0 4) (_x9 : ¬ p 1 4) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 4 1 2 6 (by decide)).2 _x6 _x4 _x9 _x7 _x15
theorem c119 (_x6 : p 0 6) (_x4 : p 0 4) (_x13 : p 2 4) (_x7 : p 1 2) (_x11 : p 1 6) : False := by
  exact (h.ban5 0 4 2 1 6 (by decide)).1 _x6 _x4 _x13 _x7 _x11
theorem c121 (_x6 : p 0 6) (_x1 : p 0 1) (_x7 : p 1 2) (_x14 : p 2 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 1 2 5 6 (by decide)).1 _x6 _x1 _x7 _x14 _x21
theorem c122 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x14 : ¬ p 2 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 1 2 5 6 (by decide)).2 _x6 _x1 _x7 _x14 _x21
theorem c123 (_x5 : p 0 5) (_x1 : p 0 1) (_x7 : p 1 2) (_x15 : p 2 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 1 2 6 5 (by decide)).1 _x5 _x1 _x7 _x15 _x21
theorem c124 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 1 2 6 5 (by decide)).2 _x5 _x1 _x7 _x15 _x21
theorem c125 (_x6 : p 0 6) (_x1 : p 0 1) (_x10 : p 1 5) (_x14 : p 2 5) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 1 5 2 6 (by decide)).1 _x6 _x1 _x10 _x14 _x15
theorem c126 (_x6 : ¬ p 0 6) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x14 : ¬ p 2 5) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 1 5 2 6 (by decide)).2 _x6 _x1 _x10 _x14 _x15
theorem c127 (_x2 : p 0 2) (_x1 : p 0 1) (_x10 : p 1 5) (_x21 : p 5 6) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 1 5 6 2 (by decide)).1 _x2 _x1 _x10 _x21 _x15
theorem c128 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 1 5 6 2 (by decide)).2 _x2 _x1 _x10 _x21 _x15
theorem c129 (_x5 : p 0 5) (_x1 : p 0 1) (_x11 : p 1 6) (_x15 : p 2 6) (_x14 : p 2 5) : False := by
  exact (h.ban5 0 1 6 2 5 (by decide)).1 _x5 _x1 _x11 _x15 _x14
theorem c130 (_x5 : ¬ p 0 5) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x15 : ¬ p 2 6) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 0 1 6 2 5 (by decide)).2 _x5 _x1 _x11 _x15 _x14
theorem c131 (_x2 : p 0 2) (_x1 : p 0 1) (_x11 : p 1 6) (_x21 : p 5 6) (_x14 : p 2 5) : False := by
  exact (h.ban5 0 1 6 5 2 (by decide)).1 _x2 _x1 _x11 _x21 _x14
theorem c132 (_x2 : ¬ p 0 2) (_x1 : ¬ p 0 1) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) (_x14 : ¬ p 2 5) : False := by
  exact (h.ban5 0 1 6 5 2 (by decide)).2 _x2 _x1 _x11 _x21 _x14
theorem c133 (_x6 : p 0 6) (_x2 : p 0 2) (_x7 : p 1 2) (_x10 : p 1 5) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 2 1 5 6 (by decide)).1 _x6 _x2 _x7 _x10 _x21
theorem c134 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x10 : ¬ p 1 5) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 2 1 5 6 (by decide)).2 _x6 _x2 _x7 _x10 _x21
theorem c135 (_x5 : p 0 5) (_x2 : p 0 2) (_x7 : p 1 2) (_x11 : p 1 6) (_x21 : p 5 6) : False := by
  exact (h.ban5 0 2 1 6 5 (by decide)).1 _x5 _x2 _x7 _x11 _x21
theorem c136 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x7 : ¬ p 1 2) (_x11 : ¬ p 1 6) (_x21 : ¬ p 5 6) : False := by
  exact (h.ban5 0 2 1 6 5 (by decide)).2 _x5 _x2 _x7 _x11 _x21
theorem c137 (_x6 : p 0 6) (_x2 : p 0 2) (_x14 : p 2 5) (_x10 : p 1 5) (_x11 : p 1 6) : False := by
  exact (h.ban5 0 2 5 1 6 (by decide)).1 _x6 _x2 _x14 _x10 _x11
theorem c138 (_x6 : ¬ p 0 6) (_x2 : ¬ p 0 2) (_x14 : ¬ p 2 5) (_x10 : ¬ p 1 5) (_x11 : ¬ p 1 6) : False := by
  exact (h.ban5 0 2 5 1 6 (by decide)).2 _x6 _x2 _x14 _x10 _x11
theorem c139 (_x5 : p 0 5) (_x2 : p 0 2) (_x15 : p 2 6) (_x11 : p 1 6) (_x10 : p 1 5) : False := by
  exact (h.ban5 0 2 6 1 5 (by decide)).1 _x5 _x2 _x15 _x11 _x10
theorem c140 (_x5 : ¬ p 0 5) (_x2 : ¬ p 0 2) (_x15 : ¬ p 2 6) (_x11 : ¬ p 1 6) (_x10 : ¬ p 1 5) : False := by
  exact (h.ban5 0 2 6 1 5 (by decide)).2 _x5 _x2 _x15 _x11 _x10
theorem c141 (_x6 : p 0 6) (_x5 : p 0 5) (_x10 : p 1 5) (_x7 : p 1 2) (_x15 : p 2 6) : False := by
  exact (h.ban5 0 5 1 2 6 (by decide)).1 _x6 _x5 _x10 _x7 _x15
theorem c142 (_x6 : ¬ p 0 6) (_x5 : ¬ p 0 5) (_x10 : ¬ p 1 5) (_x7 : ¬ p 1 2) (_x15 : ¬ p 2 6) : False := by
  exact (h.ban5 0 5 1 2 6 (by decide)).2 _x6 _x5 _x10 _x7 _x15
end A5.SevenCirc
