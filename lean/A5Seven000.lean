import A5SevenDefs
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c1 (_x1 : ¬ p false 0 1) (_x22 : ¬ p true 0 1) : False := by
  exact (h.cover 0 1 (by decide)).elim _x1 _x22
theorem c2 (_x2 : ¬ p false 0 2) (_x23 : ¬ p true 0 2) : False := by
  exact (h.cover 0 2 (by decide)).elim _x2 _x23
theorem c3 (_x3 : ¬ p false 0 3) (_x24 : ¬ p true 0 3) : False := by
  exact (h.cover 0 3 (by decide)).elim _x3 _x24
theorem c4 (_x4 : ¬ p false 0 4) (_x25 : ¬ p true 0 4) : False := by
  exact (h.cover 0 4 (by decide)).elim _x4 _x25
theorem c5 (_x5 : ¬ p false 0 5) (_x26 : ¬ p true 0 5) : False := by
  exact (h.cover 0 5 (by decide)).elim _x5 _x26
theorem c6 (_x6 : ¬ p false 0 6) (_x27 : ¬ p true 0 6) : False := by
  exact (h.cover 0 6 (by decide)).elim _x6 _x27
theorem c7 (_x7 : ¬ p false 1 2) (_x28 : ¬ p true 1 2) : False := by
  exact (h.cover 1 2 (by decide)).elim _x7 _x28
theorem c8 (_x8 : ¬ p false 1 3) (_x29 : ¬ p true 1 3) : False := by
  exact (h.cover 1 3 (by decide)).elim _x8 _x29
theorem c9 (_x9 : ¬ p false 1 4) (_x30 : ¬ p true 1 4) : False := by
  exact (h.cover 1 4 (by decide)).elim _x9 _x30
theorem c10 (_x10 : ¬ p false 1 5) (_x31 : ¬ p true 1 5) : False := by
  exact (h.cover 1 5 (by decide)).elim _x10 _x31
theorem c11 (_x11 : ¬ p false 1 6) (_x32 : ¬ p true 1 6) : False := by
  exact (h.cover 1 6 (by decide)).elim _x11 _x32
theorem c12 (_x12 : ¬ p false 2 3) (_x33 : ¬ p true 2 3) : False := by
  exact (h.cover 2 3 (by decide)).elim _x12 _x33
theorem c13 (_x13 : ¬ p false 2 4) (_x34 : ¬ p true 2 4) : False := by
  exact (h.cover 2 4 (by decide)).elim _x13 _x34
theorem c14 (_x14 : ¬ p false 2 5) (_x35 : ¬ p true 2 5) : False := by
  exact (h.cover 2 5 (by decide)).elim _x14 _x35
theorem c15 (_x15 : ¬ p false 2 6) (_x36 : ¬ p true 2 6) : False := by
  exact (h.cover 2 6 (by decide)).elim _x15 _x36
theorem c16 (_x16 : ¬ p false 3 4) (_x37 : ¬ p true 3 4) : False := by
  exact (h.cover 3 4 (by decide)).elim _x16 _x37
theorem c17 (_x17 : ¬ p false 3 5) (_x38 : ¬ p true 3 5) : False := by
  exact (h.cover 3 5 (by decide)).elim _x17 _x38
theorem c18 (_x18 : ¬ p false 3 6) (_x39 : ¬ p true 3 6) : False := by
  exact (h.cover 3 6 (by decide)).elim _x18 _x39
theorem c19 (_x19 : ¬ p false 4 5) (_x40 : ¬ p true 4 5) : False := by
  exact (h.cover 4 5 (by decide)).elim _x19 _x40
theorem c20 (_x20 : ¬ p false 4 6) (_x41 : ¬ p true 4 6) : False := by
  exact (h.cover 4 6 (by decide)).elim _x20 _x41
theorem c21 (_x21 : ¬ p false 5 6) (_x42 : ¬ p true 5 6) : False := by
  exact (h.cover 5 6 (by decide)).elim _x21 _x42
theorem c22 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 1 2 3 4 5 (by decide) _x5 _x1 _x7 _x12 _x16 _x19
theorem c23 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 1 2 3 4 5 (by decide) _x26 _x22 _x28 _x33 _x37 _x40
theorem c24 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 1 2 3 5 4 (by decide) _x4 _x1 _x7 _x12 _x17 _x19
theorem c25 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 1 2 3 5 4 (by decide) _x25 _x22 _x28 _x33 _x38 _x40
theorem c26 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 1 2 4 3 5 (by decide) _x5 _x1 _x7 _x13 _x16 _x17
theorem c27 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 1 2 4 3 5 (by decide) _x26 _x22 _x28 _x34 _x37 _x38
theorem c28 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 1 2 4 5 3 (by decide) _x3 _x1 _x7 _x13 _x19 _x17
theorem c29 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 1 2 4 5 3 (by decide) _x24 _x22 _x28 _x34 _x40 _x38
theorem c30 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 1 2 5 3 4 (by decide) _x4 _x1 _x7 _x14 _x17 _x16
theorem c31 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 1 2 5 3 4 (by decide) _x25 _x22 _x28 _x35 _x38 _x37
theorem c32 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 1 2 5 4 3 (by decide) _x3 _x1 _x7 _x14 _x19 _x16
theorem c33 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 1 2 5 4 3 (by decide) _x24 _x22 _x28 _x35 _x40 _x37
theorem c34 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 1 3 2 4 5 (by decide) _x5 _x1 _x8 _x12 _x13 _x19
theorem c35 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 1 3 2 4 5 (by decide) _x26 _x22 _x29 _x33 _x34 _x40
theorem c36 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 1 3 2 5 4 (by decide) _x4 _x1 _x8 _x12 _x14 _x19
theorem c37 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 1 3 2 5 4 (by decide) _x25 _x22 _x29 _x33 _x35 _x40
theorem c38 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 1 3 4 2 5 (by decide) _x5 _x1 _x8 _x16 _x13 _x14
theorem c39 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 1 3 4 2 5 (by decide) _x26 _x22 _x29 _x37 _x34 _x35
theorem c40 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 1 3 4 5 2 (by decide) _x2 _x1 _x8 _x16 _x19 _x14
theorem c41 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 1 3 4 5 2 (by decide) _x23 _x22 _x29 _x37 _x40 _x35
theorem c42 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 1 3 5 2 4 (by decide) _x4 _x1 _x8 _x17 _x14 _x13
theorem c43 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 1 3 5 2 4 (by decide) _x25 _x22 _x29 _x38 _x35 _x34
theorem c44 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 1 3 5 4 2 (by decide) _x2 _x1 _x8 _x17 _x19 _x13
theorem c45 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 1 3 5 4 2 (by decide) _x23 _x22 _x29 _x38 _x40 _x34
theorem c46 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 1 4 2 3 5 (by decide) _x5 _x1 _x9 _x13 _x12 _x17
theorem c47 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 1 4 2 3 5 (by decide) _x26 _x22 _x30 _x34 _x33 _x38
theorem c48 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 1 4 2 5 3 (by decide) _x3 _x1 _x9 _x13 _x14 _x17
theorem c49 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 1 4 2 5 3 (by decide) _x24 _x22 _x30 _x34 _x35 _x38
theorem c50 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 1 4 3 2 5 (by decide) _x5 _x1 _x9 _x16 _x12 _x14
theorem c51 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 1 4 3 2 5 (by decide) _x26 _x22 _x30 _x37 _x33 _x35
theorem c52 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 1 4 3 5 2 (by decide) _x2 _x1 _x9 _x16 _x17 _x14
theorem c53 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 1 4 3 5 2 (by decide) _x23 _x22 _x30 _x37 _x38 _x35
theorem c54 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x12 : p false 2 3) : False := by
  exact h.cycle false 0 1 4 5 2 3 (by decide) _x3 _x1 _x9 _x19 _x14 _x12
theorem c55 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) : False := by
  exact h.cycle true 0 1 4 5 2 3 (by decide) _x24 _x22 _x30 _x40 _x35 _x33
theorem c56 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) : False := by
  exact h.cycle false 0 1 4 5 3 2 (by decide) _x2 _x1 _x9 _x19 _x17 _x12
theorem c57 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x33 : p true 2 3) : False := by
  exact h.cycle true 0 1 4 5 3 2 (by decide) _x23 _x22 _x30 _x40 _x38 _x33
theorem c58 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 1 5 2 3 4 (by decide) _x4 _x1 _x10 _x14 _x12 _x16
theorem c59 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 1 5 2 3 4 (by decide) _x25 _x22 _x31 _x35 _x33 _x37
theorem c60 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 1 5 2 4 3 (by decide) _x3 _x1 _x10 _x14 _x13 _x16
theorem c61 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 1 5 2 4 3 (by decide) _x24 _x22 _x31 _x35 _x34 _x37
theorem c62 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 1 5 3 2 4 (by decide) _x4 _x1 _x10 _x17 _x12 _x13
theorem c63 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 1 5 3 2 4 (by decide) _x25 _x22 _x31 _x38 _x33 _x34
theorem c64 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 1 5 3 4 2 (by decide) _x2 _x1 _x10 _x17 _x16 _x13
theorem c65 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 1 5 3 4 2 (by decide) _x23 _x22 _x31 _x38 _x37 _x34
theorem c66 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x12 : p false 2 3) : False := by
  exact h.cycle false 0 1 5 4 2 3 (by decide) _x3 _x1 _x10 _x19 _x13 _x12
theorem c67 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x33 : p true 2 3) : False := by
  exact h.cycle true 0 1 5 4 2 3 (by decide) _x24 _x22 _x31 _x40 _x34 _x33
theorem c68 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x12 : p false 2 3) : False := by
  exact h.cycle false 0 1 5 4 3 2 (by decide) _x2 _x1 _x10 _x19 _x16 _x12
theorem c69 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x33 : p true 2 3) : False := by
  exact h.cycle true 0 1 5 4 3 2 (by decide) _x23 _x22 _x31 _x40 _x37 _x33
theorem c70 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 2 1 3 4 5 (by decide) _x5 _x2 _x7 _x8 _x16 _x19
theorem c71 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 2 1 3 4 5 (by decide) _x26 _x23 _x28 _x29 _x37 _x40
theorem c72 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 2 1 3 5 4 (by decide) _x4 _x2 _x7 _x8 _x17 _x19
theorem c73 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 2 1 3 5 4 (by decide) _x25 _x23 _x28 _x29 _x38 _x40
theorem c74 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 2 1 4 3 5 (by decide) _x5 _x2 _x7 _x9 _x16 _x17
theorem c75 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 2 1 4 3 5 (by decide) _x26 _x23 _x28 _x30 _x37 _x38
theorem c76 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 2 1 4 5 3 (by decide) _x3 _x2 _x7 _x9 _x19 _x17
theorem c77 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 2 1 4 5 3 (by decide) _x24 _x23 _x28 _x30 _x40 _x38
theorem c78 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 2 1 5 3 4 (by decide) _x4 _x2 _x7 _x10 _x17 _x16
theorem c79 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 2 1 5 3 4 (by decide) _x25 _x23 _x28 _x31 _x38 _x37
theorem c80 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 2 1 5 4 3 (by decide) _x3 _x2 _x7 _x10 _x19 _x16
theorem c81 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 2 1 5 4 3 (by decide) _x24 _x23 _x28 _x31 _x40 _x37
theorem c82 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x9 : p false 1 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 2 3 1 4 5 (by decide) _x5 _x2 _x12 _x8 _x9 _x19
theorem c83 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 2 3 1 4 5 (by decide) _x26 _x23 _x33 _x29 _x30 _x40
theorem c84 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 2 3 1 5 4 (by decide) _x4 _x2 _x12 _x8 _x10 _x19
theorem c85 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 2 3 1 5 4 (by decide) _x25 _x23 _x33 _x29 _x31 _x40
theorem c86 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 2 3 4 1 5 (by decide) _x5 _x2 _x12 _x16 _x9 _x10
theorem c87 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 2 3 4 1 5 (by decide) _x26 _x23 _x33 _x37 _x30 _x31
theorem c88 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x9 : p false 1 4) : False := by
  exact h.cycle false 0 2 3 5 1 4 (by decide) _x4 _x2 _x12 _x17 _x10 _x9
theorem c89 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x30 : p true 1 4) : False := by
  exact h.cycle true 0 2 3 5 1 4 (by decide) _x25 _x23 _x33 _x38 _x31 _x30
theorem c90 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 2 4 1 3 5 (by decide) _x5 _x2 _x13 _x9 _x8 _x17
theorem c91 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 2 4 1 3 5 (by decide) _x26 _x23 _x34 _x30 _x29 _x38
theorem c92 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 2 4 1 5 3 (by decide) _x3 _x2 _x13 _x9 _x10 _x17
theorem c93 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 2 4 1 5 3 (by decide) _x24 _x23 _x34 _x30 _x31 _x38
theorem c94 (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 2 4 3 1 5 (by decide) _x5 _x2 _x13 _x16 _x8 _x10
theorem c95 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 2 4 3 1 5 (by decide) _x26 _x23 _x34 _x37 _x29 _x31
theorem c96 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x8 : p false 1 3) : False := by
  exact h.cycle false 0 2 4 5 1 3 (by decide) _x3 _x2 _x13 _x19 _x10 _x8
theorem c97 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x29 : p true 1 3) : False := by
  exact h.cycle true 0 2 4 5 1 3 (by decide) _x24 _x23 _x34 _x40 _x31 _x29
theorem c98 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 2 5 1 3 4 (by decide) _x4 _x2 _x14 _x10 _x8 _x16
theorem c99 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x29 : p true 1 3) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 2 5 1 3 4 (by decide) _x25 _x23 _x35 _x31 _x29 _x37
theorem c100 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 2 5 1 4 3 (by decide) _x3 _x2 _x14 _x10 _x9 _x16
theorem c101 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 2 5 1 4 3 (by decide) _x24 _x23 _x35 _x31 _x30 _x37
theorem c102 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x9 : p false 1 4) : False := by
  exact h.cycle false 0 2 5 3 1 4 (by decide) _x4 _x2 _x14 _x17 _x8 _x9
theorem c103 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  exact h.cycle true 0 2 5 3 1 4 (by decide) _x25 _x23 _x35 _x38 _x29 _x30
theorem c104 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x8 : p false 1 3) : False := by
  exact h.cycle false 0 2 5 4 1 3 (by decide) _x3 _x2 _x14 _x19 _x9 _x8
theorem c105 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x29 : p true 1 3) : False := by
  exact h.cycle true 0 2 5 4 1 3 (by decide) _x24 _x23 _x35 _x40 _x30 _x29
theorem c106 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 3 1 2 4 5 (by decide) _x5 _x3 _x8 _x7 _x13 _x19
theorem c107 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 3 1 2 4 5 (by decide) _x26 _x24 _x29 _x28 _x34 _x40
theorem c108 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 3 1 2 5 4 (by decide) _x4 _x3 _x8 _x7 _x14 _x19
theorem c109 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 3 1 2 5 4 (by decide) _x25 _x24 _x29 _x28 _x35 _x40
theorem c110 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 3 1 4 2 5 (by decide) _x5 _x3 _x8 _x9 _x13 _x14
theorem c111 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 3 1 4 2 5 (by decide) _x26 _x24 _x29 _x30 _x34 _x35
theorem c112 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 3 1 5 2 4 (by decide) _x4 _x3 _x8 _x10 _x14 _x13
theorem c113 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 3 1 5 2 4 (by decide) _x25 _x24 _x29 _x31 _x35 _x34
theorem c114 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 3 2 1 4 5 (by decide) _x5 _x3 _x12 _x7 _x9 _x19
theorem c115 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 3 2 1 4 5 (by decide) _x26 _x24 _x33 _x28 _x30 _x40
theorem c116 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  exact h.cycle false 0 3 2 1 5 4 (by decide) _x4 _x3 _x12 _x7 _x10 _x19
theorem c117 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x40 : p true 4 5) : False := by
  exact h.cycle true 0 3 2 1 5 4 (by decide) _x25 _x24 _x33 _x28 _x31 _x40
theorem c118 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 3 2 4 1 5 (by decide) _x5 _x3 _x12 _x13 _x9 _x10
theorem c119 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 3 2 4 1 5 (by decide) _x26 _x24 _x33 _x34 _x30 _x31
theorem c120 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x9 : p false 1 4) : False := by
  exact h.cycle false 0 3 2 5 1 4 (by decide) _x4 _x3 _x12 _x14 _x10 _x9
theorem c121 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x30 : p true 1 4) : False := by
  exact h.cycle true 0 3 2 5 1 4 (by decide) _x25 _x24 _x33 _x35 _x31 _x30
theorem c122 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 3 4 1 2 5 (by decide) _x5 _x3 _x16 _x9 _x7 _x14
theorem c123 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 3 4 1 2 5 (by decide) _x26 _x24 _x37 _x30 _x28 _x35
theorem c124 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 3 4 2 1 5 (by decide) _x5 _x3 _x16 _x13 _x7 _x10
theorem c125 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 3 4 2 1 5 (by decide) _x26 _x24 _x37 _x34 _x28 _x31
theorem c126 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 3 5 1 2 4 (by decide) _x4 _x3 _x17 _x10 _x7 _x13
theorem c127 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 3 5 1 2 4 (by decide) _x25 _x24 _x38 _x31 _x28 _x34
theorem c128 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x9 : p false 1 4) : False := by
  exact h.cycle false 0 3 5 2 1 4 (by decide) _x4 _x3 _x17 _x14 _x7 _x9
theorem c129 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x30 : p true 1 4) : False := by
  exact h.cycle true 0 3 5 2 1 4 (by decide) _x25 _x24 _x38 _x35 _x28 _x30
theorem c130 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 4 1 2 3 5 (by decide) _x5 _x4 _x9 _x7 _x12 _x17
theorem c131 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 4 1 2 3 5 (by decide) _x26 _x25 _x30 _x28 _x33 _x38
theorem c132 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 4 1 3 2 5 (by decide) _x5 _x4 _x9 _x8 _x12 _x14
theorem c133 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 4 1 3 2 5 (by decide) _x26 _x25 _x30 _x29 _x33 _x35
theorem c134 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x17 : p false 3 5) : False := by
  exact h.cycle false 0 4 2 1 3 5 (by decide) _x5 _x4 _x13 _x7 _x8 _x17
theorem c135 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  exact h.cycle true 0 4 2 1 3 5 (by decide) _x26 _x25 _x34 _x28 _x29 _x38
theorem c136 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 4 2 3 1 5 (by decide) _x5 _x4 _x13 _x12 _x8 _x10
theorem c137 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 4 2 3 1 5 (by decide) _x26 _x25 _x34 _x33 _x29 _x31
theorem c138 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x14 : p false 2 5) : False := by
  exact h.cycle false 0 4 3 1 2 5 (by decide) _x5 _x4 _x16 _x8 _x7 _x14
theorem c139 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x28 : p true 1 2) (_x35 : p true 2 5) : False := by
  exact h.cycle true 0 4 3 1 2 5 (by decide) _x26 _x25 _x37 _x29 _x28 _x35
theorem c140 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x10 : p false 1 5) : False := by
  exact h.cycle false 0 4 3 2 1 5 (by decide) _x5 _x4 _x16 _x12 _x7 _x10
theorem c141 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x31 : p true 1 5) : False := by
  exact h.cycle true 0 4 3 2 1 5 (by decide) _x26 _x25 _x37 _x33 _x28 _x31
theorem c142 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 1 2 3 4 6 (by decide) _x6 _x1 _x7 _x12 _x16 _x20
theorem c143 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 1 2 3 4 6 (by decide) _x27 _x22 _x28 _x33 _x37 _x41
theorem c144 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 1 2 3 6 4 (by decide) _x4 _x1 _x7 _x12 _x18 _x20
theorem c145 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 1 2 3 6 4 (by decide) _x25 _x22 _x28 _x33 _x39 _x41
theorem c146 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 1 2 4 3 6 (by decide) _x6 _x1 _x7 _x13 _x16 _x18
theorem c147 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 1 2 4 3 6 (by decide) _x27 _x22 _x28 _x34 _x37 _x39
theorem c148 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 1 2 4 6 3 (by decide) _x3 _x1 _x7 _x13 _x20 _x18
theorem c149 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 1 2 4 6 3 (by decide) _x24 _x22 _x28 _x34 _x41 _x39
theorem c150 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 1 2 6 3 4 (by decide) _x4 _x1 _x7 _x15 _x18 _x16
theorem c151 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 1 2 6 3 4 (by decide) _x25 _x22 _x28 _x36 _x39 _x37
theorem c152 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 1 2 6 4 3 (by decide) _x3 _x1 _x7 _x15 _x20 _x16
theorem c153 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 1 2 6 4 3 (by decide) _x24 _x22 _x28 _x36 _x41 _x37
theorem c154 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 1 3 2 4 6 (by decide) _x6 _x1 _x8 _x12 _x13 _x20
theorem c155 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 1 3 2 4 6 (by decide) _x27 _x22 _x29 _x33 _x34 _x41
theorem c156 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 1 3 2 6 4 (by decide) _x4 _x1 _x8 _x12 _x15 _x20
theorem c157 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 1 3 2 6 4 (by decide) _x25 _x22 _x29 _x33 _x36 _x41
theorem c158 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 1 3 4 2 6 (by decide) _x6 _x1 _x8 _x16 _x13 _x15
theorem c159 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 1 3 4 2 6 (by decide) _x27 _x22 _x29 _x37 _x34 _x36
theorem c160 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 1 3 4 6 2 (by decide) _x2 _x1 _x8 _x16 _x20 _x15
theorem c161 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 1 3 4 6 2 (by decide) _x23 _x22 _x29 _x37 _x41 _x36
theorem c162 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 1 3 6 2 4 (by decide) _x4 _x1 _x8 _x18 _x15 _x13
theorem c163 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 1 3 6 2 4 (by decide) _x25 _x22 _x29 _x39 _x36 _x34
theorem c164 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 1 3 6 4 2 (by decide) _x2 _x1 _x8 _x18 _x20 _x13
theorem c165 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 1 3 6 4 2 (by decide) _x23 _x22 _x29 _x39 _x41 _x34
theorem c166 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 1 4 2 3 6 (by decide) _x6 _x1 _x9 _x13 _x12 _x18
theorem c167 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 1 4 2 3 6 (by decide) _x27 _x22 _x30 _x34 _x33 _x39
theorem c168 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 1 4 2 6 3 (by decide) _x3 _x1 _x9 _x13 _x15 _x18
theorem c169 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 1 4 2 6 3 (by decide) _x24 _x22 _x30 _x34 _x36 _x39
theorem c170 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 1 4 3 2 6 (by decide) _x6 _x1 _x9 _x16 _x12 _x15
theorem c171 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 1 4 3 2 6 (by decide) _x27 _x22 _x30 _x37 _x33 _x36
theorem c172 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x15 : p false 2 6) : False := by
  exact h.cycle false 0 1 4 3 6 2 (by decide) _x2 _x1 _x9 _x16 _x18 _x15
theorem c173 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x36 : p true 2 6) : False := by
  exact h.cycle true 0 1 4 3 6 2 (by decide) _x23 _x22 _x30 _x37 _x39 _x36
theorem c174 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x12 : p false 2 3) : False := by
  exact h.cycle false 0 1 4 6 2 3 (by decide) _x3 _x1 _x9 _x20 _x15 _x12
theorem c175 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x33 : p true 2 3) : False := by
  exact h.cycle true 0 1 4 6 2 3 (by decide) _x24 _x22 _x30 _x41 _x36 _x33
theorem c176 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x12 : p false 2 3) : False := by
  exact h.cycle false 0 1 4 6 3 2 (by decide) _x2 _x1 _x9 _x20 _x18 _x12
theorem c177 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x33 : p true 2 3) : False := by
  exact h.cycle true 0 1 4 6 3 2 (by decide) _x23 _x22 _x30 _x41 _x39 _x33
theorem c178 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 1 6 2 3 4 (by decide) _x4 _x1 _x11 _x15 _x12 _x16
theorem c179 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 1 6 2 3 4 (by decide) _x25 _x22 _x32 _x36 _x33 _x37
theorem c180 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 1 6 2 4 3 (by decide) _x3 _x1 _x11 _x15 _x13 _x16
theorem c181 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 1 6 2 4 3 (by decide) _x24 _x22 _x32 _x36 _x34 _x37
theorem c182 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 1 6 3 2 4 (by decide) _x4 _x1 _x11 _x18 _x12 _x13
theorem c183 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 1 6 3 2 4 (by decide) _x25 _x22 _x32 _x39 _x33 _x34
theorem c184 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x13 : p false 2 4) : False := by
  exact h.cycle false 0 1 6 3 4 2 (by decide) _x2 _x1 _x11 _x18 _x16 _x13
theorem c185 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x34 : p true 2 4) : False := by
  exact h.cycle true 0 1 6 3 4 2 (by decide) _x23 _x22 _x32 _x39 _x37 _x34
theorem c186 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x12 : p false 2 3) : False := by
  exact h.cycle false 0 1 6 4 2 3 (by decide) _x3 _x1 _x11 _x20 _x13 _x12
theorem c187 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x33 : p true 2 3) : False := by
  exact h.cycle true 0 1 6 4 2 3 (by decide) _x24 _x22 _x32 _x41 _x34 _x33
theorem c188 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x12 : p false 2 3) : False := by
  exact h.cycle false 0 1 6 4 3 2 (by decide) _x2 _x1 _x11 _x20 _x16 _x12
theorem c189 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x33 : p true 2 3) : False := by
  exact h.cycle true 0 1 6 4 3 2 (by decide) _x23 _x22 _x32 _x41 _x37 _x33
theorem c190 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 2 1 3 4 6 (by decide) _x6 _x2 _x7 _x8 _x16 _x20
theorem c191 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 2 1 3 4 6 (by decide) _x27 _x23 _x28 _x29 _x37 _x41
theorem c192 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  exact h.cycle false 0 2 1 3 6 4 (by decide) _x4 _x2 _x7 _x8 _x18 _x20
theorem c193 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  exact h.cycle true 0 2 1 3 6 4 (by decide) _x25 _x23 _x28 _x29 _x39 _x41
theorem c194 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 2 1 4 3 6 (by decide) _x6 _x2 _x7 _x9 _x16 _x18
theorem c195 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 2 1 4 3 6 (by decide) _x27 _x23 _x28 _x30 _x37 _x39
theorem c196 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x18 : p false 3 6) : False := by
  exact h.cycle false 0 2 1 4 6 3 (by decide) _x3 _x2 _x7 _x9 _x20 _x18
theorem c197 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x39 : p true 3 6) : False := by
  exact h.cycle true 0 2 1 4 6 3 (by decide) _x24 _x23 _x28 _x30 _x41 _x39
theorem c198 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 2 1 6 3 4 (by decide) _x4 _x2 _x7 _x11 _x18 _x16
theorem c199 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  exact h.cycle true 0 2 1 6 3 4 (by decide) _x25 _x23 _x28 _x32 _x39 _x37
theorem c200 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x16 : p false 3 4) : False := by
  exact h.cycle false 0 2 1 6 4 3 (by decide) _x3 _x2 _x7 _x11 _x20 _x16
end A5.SevenCert
