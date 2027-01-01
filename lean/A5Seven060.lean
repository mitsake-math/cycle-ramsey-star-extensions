import A5Seven059
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c12985 (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1751 h _x24 _x29 _x37 _x38 _x27 _x32 _x36 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1750 h _x24 _x29 _x37 _x38 _x27 _x32 _x36 t)
  exact c437 h _x25 _x23 _x28 _x31 h1 h0
theorem c12986 (_x30 : p true 1 4) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c89 h _x25 _x23 _x33 t _x31 _x30
  have h1 : ¬ p true 0 3 := fun t => c121 h _x25 t _x33 _x35 _x31 _x30
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c12985 h t h1 h0 _x31 _x32 _x25 _x23 _x37 _x28 _x29 _x27)
  have h3 : ¬ p true 4 6 := fun t => c403 h _x26 _x22 _x30 t h2 _x35
  have h4 : ¬ p true 5 6 := fun t => c465 h _x25 _x23 h2 t _x31 _x30
  exact c1749 h h1 _x29 _x37 h0 _x27 _x32 h3 h4
theorem c12987 (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c25 h _x25 _x22 _x28 _x33 _x38 t
  have h1 : ¬ p true 2 4 := fun t => c63 h _x25 _x22 _x31 _x38 _x33 t
  exact c1841 h _x30 h1 _x37 h0 _x27 _x32 _x36 _x39
theorem c12988 (_x17 : p false 3 5) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c814 h _x11 _x8 _x17 _x19 t _x15
  have h1 : ¬ p false 0 4 := fun t => c604 h _x6 t _x19 _x17 _x8 _x11
  have h2 : ¬ p false 2 3 := fun t => c844 h _x11 _x9 _x19 _x17 t _x15
  have h3 : ¬ p false 0 3 := fun t => c574 h _x6 t _x17 _x19 _x9 _x11
  exact c936 h _x1 h3 h1 _x5 _x7 h2 h0 _x14
theorem c12989 (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c63 h _x25 _x22 _x31 _x38 _x33 t
  have h1 : ¬ p true 4 5 := fun t => c25 h _x25 _x22 _x28 _x33 _x38 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c12987 h _x38 t _x36 _x30 _x33 _x31 _x32 _x25 _x22 _x37 _x28 _x27)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c1840 h _x30 h0 _x37 h1 _x27 _x32 _x36 t)
  exact c265 h _x26 _x22 _x28 _x33 h2 h3
theorem c12990 (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p true 1 6 := fun t => c12981 h t _x15 _x25 _x1 _x37 _x7 _x29 _x27
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 2 5 := fun t => c806 h h4 h1 h2 h0 t _x15
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 0 5 := fun t => c620 h h7 t h0 h2 h1 h4
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12984 h t _x10 _x15 _x25 _x1 _x37 _x7 _x29 _x27)
  have h16 : ¬ p true 1 4 := fun t => c12986 h t h15 h14 h6 h9 h3 _x25 h10 h12 _x37 h13 _x29 _x27
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 3 5 := fun t => c12988 h t h17 h5 h8 h4 _x15 _x1 h0 _x7 h1 h7
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h20 : ¬ p true 4 5 := fun t => c25 h _x25 h10 h13 h15 h19 t
  have h21 : ¬ p true 2 4 := fun t => c63 h _x25 h10 h14 h19 h15 t
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c12989 h t h19 h16 h15 h14 h9 h3 _x25 h10 _x37 h13 _x27)
  have h24 : ¬ p false 0 3 := fun t => c230 h h7 t h1 h17 h22 _x15
  have h25 : ¬ p true 3 6 := fun t => c293 h h12 h10 h14 h19 t h23
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c3 h h24 t)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c1839 h h16 h21 _x37 h20 _x27 h3 h25 t)
  exact c273 h h26 h10 h13 h23 h27 h19
theorem c12991 (_x17 : p false 3 5) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c806 h _x11 _x8 _x16 _x19 t _x15
  have h1 : ¬ p false 0 5 := fun t => c620 h _x6 t _x19 _x16 _x8 _x11
  have h2 : ¬ p false 2 4 := fun t => c814 h _x11 _x8 _x17 _x19 t _x15
  have h3 : ¬ p false 0 4 := fun t => c598 h _x6 t _x16 _x17 _x10 _x11
  exact c936 h _x1 _x3 h3 h1 _x7 _x12 h2 h0
theorem c12992 (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c602 h _x6 t _x19 _x10 _x8 _x18
  have h1 : ¬ p false 2 4 := fun t => c818 h _x10 _x8 _x18 _x15 t _x19
  exact c936 h _x1 _x3 h0 _x5 _x7 _x12 h1 _x14
theorem c12993 (_x15 : p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 1 6 := fun t => c12981 h t _x15 _x25 _x1 _x37 _x7 _x29 _x27
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c620 h h6 t h1 h2 h5 h8
  have h10 : ¬ p false 2 5 := fun t => c806 h h8 h5 h2 h1 t _x15
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c12990 h t _x15 _x25 _x1 _x37 _x7 _x29 _x27)
  have h14 : ¬ p false 0 3 := fun t => c554 h h6 t h5 h13 h1 h3
  have h15 : ¬ p false 2 3 := fun t => c798 h h13 h5 t _x15 h3 h1
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : ¬ p false 3 5 := fun t => c12991 h t h15 h14 h13 h8 _x15 _x1 h1 h2 _x7 h5 h6
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h20 : ¬ p true 1 4 := fun t => c131 h h11 _x25 t h4 h17 h19
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c12992 h t h15 h14 h13 h10 h9 _x15 _x1 h1 _x7 h5 h6
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p true 5 6 := fun t => c269 h h16 h0 h4 h12 t h23
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h26 : ¬ p false 0 4 := fun t => c594 h h6 t h2 h5 h13 h25
  have h27 : ¬ p false 2 4 := fun t => c804 h h13 h5 h2 t _x15 h25
  exact c6900 h _x7 h14 h9 h21 h13 h27 h25 h10 h26 _x1 h2
theorem c12994 (_x5 : ¬ p false 0 5) (_x30 : p true 1 4) (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p true 5 6 := fun t => c465 h _x25 h1 _x36 t h0 _x30
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 2 4 := fun t => c481 h h4 _x25 t _x36 _x32 h0
  have h6 : ¬ p true 2 5 := fun t => c473 h h4 _x25 _x30 _x32 _x36 t
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : ¬ p false 1 6 := fun t => c790 h t _x8 _x12 h7 _x19 h3
  have h10 : ¬ p false 0 3 := fun t => c670 h _x6 t _x12 h7 _x19 h3
  have h11 : ¬ p false 1 4 := fun t => c796 h t _x8 _x12 h8 h3 _x20
  have h12 : ¬ p false 0 4 := fun t => c714 h _x6 t _x16 _x12 h8 h3
  exact c883 h _x2 h10 h12 _x5 _x7 h11 _x10 h9
theorem c12995 (_x38 : p true 3 5) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c730 h _x6 _x5 t _x12 _x16 _x20
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 6 := fun t => c305 h h2 _x22 _x32 t _x38 h1
  have h4 : ¬ p true 0 3 := fun t => c129 h _x25 t _x38 h1 _x28 _x30
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h7 : ¬ p false 1 4 := fun t => c618 h _x6 _x5 _x19 t _x8 h5
  have h8 : ¬ p false 2 4 := fun t => c738 h _x6 _x5 _x19 t _x12 h5
  exact c11481 h _x16 _x20 h5 h6 h0 h7 _x2 _x19 h8 _x6 _x5
theorem c12996 (_x30 : p true 1 4) (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c12994 h t _x30 _x10 _x12 _x32 h0 _x25 _x19 _x2 _x16 _x20 _x7 _x8 _x6)
  have h4 : ¬ p false 2 5 := fun t => c730 h _x6 h3 t _x12 _x16 _x20
  have h5 : ¬ p false 1 6 := fun t => c620 h _x6 h3 _x19 _x16 _x8 t
  have h6 : ¬ p true 3 5 := fun t => c12995 h t h3 _x30 _x12 _x32 _x25 h1 _x19 _x2 _x16 _x20 h2 _x8 _x6
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c734 h _x6 h3 h7 _x12 t _x20
  exact c11952 h h5 _x2 _x10 _x20 _x15 _x1 h4 h7 h8 _x6 h3
theorem c12998 (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c319 h _x26 _x23 _x28 _x32 t _x38
  have h1 : ¬ p true 0 3 := fun t => c341 h t _x23 _x36 _x32 _x31 _x38
  exact c1652 h h1 _x29 _x33 h0 _x30 _x34 _x40 _x41
theorem c12999 (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x29 : ¬ p true 1 3) (_x26 : p true 0 5) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c12998 h t _x34 _x41 _x26 _x30 _x40 _x31 _x33 _x32 _x36 _x23 _x28 _x29
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1657 h t _x29 _x33 h0 _x30 _x34 _x40 _x41)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c1637 h _x29 _x33 h0 t _x30 _x34 _x40 _x41)
  exact c369 h _x26 h1 h2 _x36 _x28 _x31
theorem c13000 (_x26 : p true 0 5) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c461 h _x25 _x23 _x36 _x32 _x31 t
  have h1 : ¬ p true 4 6 := fun t => c489 h _x26 _x25 t _x36 _x28 _x31
  have h2 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t _x36 _x32 _x31
  exact c12999 h h2 h1 _x29 _x26 _x30 h0 _x31 _x33 _x32 _x36 _x23 _x28
theorem c13001 (_x10 : ¬ p false 1 5) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 1 4 := fun t => c12996 h t _x10 h0 _x32 _x15 _x25 _x1 _x19 _x2 _x16 _x20 _x7 h5 _x6
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p true 0 5 := fun t => c13000 h t h7 h6 _x33 _x32 h1 _x25 h3 h4 _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c730 h _x6 h10 t h0 _x16 _x20
  have h12 : ¬ p false 3 5 := fun t => c614 h _x6 h10 t h5 h8 _x20
  have h13 : ¬ p false 3 6 := fun t => c618 h _x6 h10 _x19 h8 h5 t
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  exact c305 h h3 h2 _x32 h16 h15 h14
theorem c13002 (_x30 : p true 1 4) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 4 5 := fun t => c459 h _x26 _x23 _x36 _x32 _x30 t
  have h3 : ¬ p true 5 6 := fun t => c469 h _x26 _x25 _x30 _x28 _x36 t
  have h4 : ¬ p true 2 5 := fun t => c473 h _x26 _x25 _x30 _x32 _x36 t
  have h5 : ¬ p true 3 6 := fun t => c249 h _x25 _x24 t _x36 _x28 _x30
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c1687 h _x29 _x33 _x37 h5 t h4 h2 h3)
  have h8 : ¬ p false 2 4 := fun t => c792 h _x10 h1 h0 t _x20 h6
  have h9 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t _x36 _x32 h7
  exact c13 h h8 h9
theorem c13003 (_x38 : p true 3 5) (_x9 : p false 1 4) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c319 h _x26 _x23 _x28 _x32 t _x38
  have h1 : ¬ p true 2 5 := fun t => c301 h _x24 _x22 _x32 _x36 t _x38
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  exact c848 h _x10 _x9 _x20 h2 _x12 h3
theorem c13004 (_x14 : p false 2 5) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x12 : p false 2 3) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c794 h t _x8 _x12 _x14 _x19 _x20
  have h1 : ¬ p false 5 6 := fun t => c796 h _x9 _x8 _x12 _x14 t _x20
  exact c8657 h h1 h0 _x15 _x3 _x5 _x1 _x14 _x2 _x9 _x12 _x10
theorem c13005 (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c13001 h t _x33 _x32 _x15 _x25 _x1 _x19 _x2 h3 _x20 _x7 _x29 _x6)
  have h8 : ¬ p false 0 5 := fun t => c610 h _x6 t h7 h5 h3 _x20
  have h9 : ¬ p false 0 3 := fun t => c554 h _x6 t h5 h7 _x19 _x20
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : ¬ p true 1 4 := fun t => c13002 h t h11 h10 h7 _x33 _x32 h0 _x25 h2 _x37 _x20 h4 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p true 3 5 := fun t => c13003 h t h13 h11 h10 h7 h6 _x32 h0 h1 h2 _x20 h4
  have h15 : ¬ p true 4 5 := fun t => c12940 h _x32 h14 _x25 h0 h1 t h2 _x37 _x20 h4 h5 _x6
  have h16 : ¬ p false 2 5 := fun t => c13004 h t h13 h9 h8 h7 h6 _x15 _x1 _x19 _x2 _x20 h5
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c12308 h h3 h16 h8 h0 h7 _x1 t _x7 _x29 _x6
  have h19 : ¬ p true 3 6 := fun t => c367 h h10 h11 t _x32 h4 h17
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c1637 h _x29 _x33 h14 h19 h12 t h15 h18)
  have h22 : ¬ p false 0 4 := fun t => c602 h _x6 t _x19 h7 h5 h20
  have h23 : ¬ p true 5 6 := fun t => c477 h h10 _x25 h21 h4 _x32 t
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c933 h _x1 h9 h22 h8 _x7 t h16 _x15)
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  exact c792 h h7 h5 h6 h24 _x20 h25
theorem c13006 (_x26 : p true 0 5) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x20 : p false 4 6) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t _x36 _x32 _x31
  have h1 : ¬ p true 2 5 := fun t => c473 h _x26 _x25 _x30 _x32 _x36 t
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  exact c690 h _x6 _x3 _x17 h3 h2 _x20
theorem c13007 (_x30 : p true 1 4) (_x10 : ¬ p false 1 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 3 6 := fun t => c209 h _x25 h2 _x33 t _x32 _x30
  have h5 : ¬ p true 0 3 := fun t => c241 h _x25 t _x33 h1 _x32 _x30
  have h6 : ¬ p true 3 5 := fun t => c89 h _x25 h2 _x33 t h0 _x30
  have h7 : ¬ p true 5 6 := fun t => c12854 h h1 _x25 _x30 t h2 _x16 _x20 h3 _x8 _x6
  have h8 : ¬ p false 2 3 := fun t => c12996 h _x30 _x10 t _x32 _x15 _x25 _x1 _x19 _x2 _x16 _x20 _x7 _x8 _x6
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h13 : ¬ p false 1 4 := fun t => c550 h _x6 h10 _x8 t _x19 h12
  have h14 : ¬ p true 0 5 := fun t => c13006 h t h11 h10 _x30 h0 _x32 h1 _x25 _x20 _x6
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c620 h _x6 h15 _x19 _x16 _x8 t
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c11519 h _x10 _x15 h8 _x20 h10 _x1 h13 _x2 _x19 t h15)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c1169 h _x1 h13 _x10 h16 _x2 h8 t _x15)
  exact c732 h _x6 h15 h18 h17 _x16 h9
theorem c13008 (_x10 : ¬ p false 1 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 4 5 := fun t => c461 h _x25 h2 h0 _x32 h5 t
  have h7 : ¬ p true 1 4 := fun t => c13007 h t _x10 _x33 _x32 _x15 _x25 _x1 _x19 _x2 _x16 _x20 _x7 h4 _x6
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p true 0 5 := fun t => c12979 h t h7 _x33 h0 h6 h5 _x32 _x25 h1 h2 h3 _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c614 h _x6 h10 t h4 h8 _x20
  have h12 : ¬ p false 3 6 := fun t => c618 h _x6 h10 _x19 h8 h4 t
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  exact c293 h h2 h1 h5 h13 h14 h0
theorem c13009 (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c792 h _x10 _x8 _x12 t _x20 _x21
  have h1 : ¬ p false 2 5 := fun t => c796 h _x9 _x8 _x12 t _x21 _x20
  exact c6900 h _x7 _x3 _x5 _x9 _x10 h0 _x21 h1 _x4 _x1 _x16
theorem c13010 (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c13005 h t _x32 _x15 _x25 _x1 _x19 _x2 _x37 _x20 _x7 _x29 _x6)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c13008 h t h5 _x32 _x15 _x25 _x1 _x19 _x2 h2 _x20 _x7 _x29 _x6)
  have h7 : ¬ p false 0 5 := fun t => c610 h _x6 t h6 h4 h2 _x20
  have h8 : ¬ p false 0 3 := fun t => c554 h _x6 t h4 h6 _x19 _x20
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : ¬ p true 4 6 := fun t => c237 h _x25 h10 h5 h3 _x32 t
  have h12 : ¬ p true 5 6 := fun t => c357 h h9 h10 h5 h3 _x32 t
  have h13 : ¬ p true 1 4 := fun t => c241 h _x25 h10 h5 h0 _x32 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : ¬ p false 0 4 := fun t => c594 h _x6 t h2 h4 h6 h14
  have h17 : ¬ p false 2 3 := fun t => c13009 h t h16 h15 h14 h8 h7 h6 _x1 h2 _x20 _x7 h4
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c935 h _x1 h8 h16 h7 _x7 h17 t _x15)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c934 h _x1 h8 h16 h7 _x7 h17 t _x15)
  have h20 : ¬ p false 3 6 := fun t => c822 h h6 h4 t _x20 h18 h19
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 2 4 := fun t => c247 h _x25 h10 h21 _x32 h3 t
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c10030 h _x32 h5 h22 h13 t _x37 h12 h3 h1 h21 h11 h9)
  exact c367 h h9 h10 h21 _x32 h3 h23
theorem c13011 (_x3 : p false 0 3) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c574 h _x6 _x3 t _x19 _x9 _x11
  have h1 : ¬ p false 5 6 := fun t => c550 h _x6 _x3 _x8 _x9 _x19 t
  have h2 : ¬ p false 2 4 := fun t => c238 h _x6 _x3 _x12 t _x9 _x11
  exact c1525 h _x2 _x7 h2 _x15 _x5 _x10 h0 h1
theorem c13012 (_x38 : p true 3 5) (_x24 : p true 0 3) (_x31 : p true 1 5) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c127 h _x25 _x24 _x38 _x31 _x28 t
  have h1 : ¬ p true 5 6 := fun t => c273 h _x24 _x22 _x28 _x36 t _x38
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  exact c790 h _x11 _x8 _x12 h2 _x19 h3
theorem c13013 (_x10 : ¬ p false 1 5) (_x33 : ¬ p true 2 3) (_x32 : ¬ p true 1 6) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p false 2 5 := fun t => c794 h h3 h2 h4 t h0 h1
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 0 5 := fun t => c620 h h8 t h0 h7 h2 h3
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h16 : ¬ p true 4 6 := fun t => c489 h h10 _x25 t h11 h14 h15
  have h17 : ¬ p true 1 4 := fun t => c12983 h t _x33 h15 h6 _x32 _x25 _x22 h0 h13 _x37 h14 _x29 _x27
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c13011 h t h18 _x10 h4 h9 h3 _x15 h0 h12 _x7 h2 h8
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p true 3 5 := fun t => c13012 h t h20 h15 h4 h3 h11 _x25 _x22 h0 h14 h2
  have h22 : ¬ p true 3 6 := fun t => c369 h h10 h20 t h11 h14 h15
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c1739 h _x29 _x33 _x37 h21 _x27 _x32 h16 t)
  have h24 : ¬ p true 2 4 := fun t => c415 h _x25 _x22 h15 h23 h11 t
  have h25 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 h14 h11 h23 t
  exact c1637 h _x29 _x33 h21 h22 h17 h24 h25 h16
theorem c13014 (_x30 : p true 1 4) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x32 : ¬ p true 1 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p false 2 5 := fun t => c794 h h3 h2 h4 t h0 h1
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 5 6 := fun t => c12854 h _x36 _x25 _x30 t h8 h9 h1 h10 h2 h11
  have h13 : ¬ p true 3 5 := fun t => c129 h _x25 _x24 t h6 h10 _x30
  exact c1739 h _x29 _x33 _x37 h13 _x27 _x32 _x41 h12
theorem c13015 (_x38 : p true 3 5) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c554 h _x6 t _x8 _x10 _x19 _x20
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 6 := fun t => c271 h h2 h3 h4 _x36 t _x38
  have h6 : ¬ p true 5 6 := fun t => c273 h h1 h3 h4 _x36 t _x38
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h9 : ¬ p false 0 4 := fun t => c602 h _x6 t _x19 _x10 _x8 h7
  exact c13009 h _x12 h9 _x9 h8 h0 _x5 _x10 _x1 _x16 _x20 _x7 _x8
theorem c13016 (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : ¬ p false 2 6 := fun t => c12993 h t _x25 _x1 _x37 _x7 _x29 _x27
  have h7 : ¬ p true 1 6 := fun t => c13010 h t h6 _x25 _x1 h2 h5 _x37 h4 _x7 _x29 h1
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c620 h h1 t h2 h0 h3 h8
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h13 : ¬ p false 2 5 := fun t => c794 h h8 h3 h12 t h2 h4
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c13013 h t _x33 h7 h6 _x25 h11 _x37 _x7 _x29 _x27)
  have h15 : ¬ p false 0 3 := fun t => c554 h h1 t h3 h14 h2 h4
  have h16 : ¬ p true 4 6 := fun t => c12308 h h0 h13 h9 h10 h14 _x1 t _x7 _x29 h1
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : ¬ p true 1 4 := fun t => c13014 h t h17 h16 _x33 h7 h10 _x25 _x37 _x7 _x29 _x27
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p true 3 5 := fun t => c13015 h t h19 h14 h12 h9 h10 _x1 h2 h0 h4 _x7 h3 h1
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h22 : ¬ p false 0 4 := fun t => c604 h h1 t h2 h21 h3 h8
  have h23 : ¬ p false 2 4 := fun t => c854 h h8 h14 h21 h12 t h4
  exact c933 h _x1 h15 h22 h9 _x7 h23 h13 h6
theorem c13017 (_x30 : p true 1 4) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : ¬ p false 0 5 := fun t => c620 h h2 t h3 h1 h4 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c489 h h7 _x25 t _x36 h0 _x31
  have h9 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h12 : ¬ p true 3 5 := fun t => c89 h _x25 h10 _x33 t _x31 _x30
  have h13 : ¬ p true 5 6 := fun t => c12854 h _x36 _x25 _x30 t h10 h1 h11 h0 h4 h2
  have h14 : ¬ p true 2 5 := fun t => c12986 h _x30 _x33 _x31 t h7 _x32 _x25 _x22 h10 _x37 h0 _x29 _x27
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c1749 h t _x29 _x37 h12 _x27 _x32 h8 h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h18 : ¬ p true 2 4 := fun t => c119 h h7 h15 _x33 t _x30 _x31
  have h19 : ¬ p false 2 4 := fun t => c802 h h5 h4 h1 t h17 h16
  exact c13 h h19 h18
theorem c13018 (_x12 : p false 2 3) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x33 : p true 2 3) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 5 := fun t => c794 h _x11 _x8 _x12 t _x19 _x20
  have h5 : ¬ p false 0 3 := fun t => c13011 h t _x9 _x10 _x12 _x5 _x11 _x15 _x19 _x2 _x7 _x8 _x6
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c295 h h6 h2 h0 t h1 _x33
  have h8 : ¬ p true 3 5 := fun t => c13012 h t h6 h0 _x12 _x11 h1 _x25 h2 _x19 h3 _x8
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h11 : ¬ p false 0 4 := fun t => c586 h _x6 t _x9 _x8 h10 h9
  have h12 : ¬ p false 2 4 := fun t => c790 h _x11 _x8 _x12 t _x19 h9
  exact c933 h _x1 h5 h11 _x5 _x7 h12 h4 _x15
theorem c13019 (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c574 h _x6 _x3 t _x19 _x9 _x11
  have h1 : ¬ p false 5 6 := fun t => c550 h _x6 _x3 _x8 _x9 _x19 t
  exact c1530 h _x2 _x7 _x12 _x15 _x5 _x10 h0 h1
theorem c13020 (_x10 : ¬ p false 1 5) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c13016 h t _x25 _x1 _x37 _x7 _x29 _x27)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h7 : ¬ p false 2 6 := fun t => c12993 h t _x25 _x1 _x37 _x7 _x29 _x27
  have h8 : ¬ p true 1 6 := fun t => c13010 h t h7 _x25 _x1 h3 h6 _x37 h5 _x7 _x29 h2
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c620 h h2 t h3 h1 h4 h9
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h16 : ¬ p true 1 4 := fun t => c13017 h t h15 h0 h8 h12 _x25 h13 _x37 _x7 _x29 _x27
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c13018 h t h17 _x10 h0 h10 h9 h7 _x25 _x1 h3 h6 h5 _x7 h4 h2
  have h19 : ¬ p false 0 3 := fun t => c13019 h t h18 h17 _x10 h10 h9 h7 h3 h6 _x7 h4 h2
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p true 5 6 := fun t => c295 h h20 h13 h15 t h12 h0
  have h22 : ¬ p true 4 5 := fun t => c117 h _x25 h20 h0 h14 h15 t
  have h23 : ¬ p true 3 6 := fun t => c369 h h11 h20 t h12 h14 h15
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c1839 h h16 t _x37 h22 _x27 h8 h23 h21)
  have h26 : ¬ p true 3 5 := fun t => c63 h _x25 h13 h15 t h0 h25
  have h27 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h26)
  have h28 : ¬ p false 0 4 := fun t => c604 h h2 t h3 h27 h4 h9
  have h29 : p false 2 4 := Classical.byContradiction (fun t => c935 h _x1 h19 h28 h10 _x7 h18 t h7)
  have h30 : p false 2 5 := Classical.byContradiction (fun t => c934 h _x1 h19 h28 h10 _x7 h18 t h7)
  exact c802 h h9 h4 h1 h29 h30 h24
theorem c13021 (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c794 h _x11 _x8 _x12 t _x19 _x20
  have h1 : ¬ p false 2 4 := fun t => c792 h _x10 _x8 _x12 t _x20 _x21
  exact c933 h _x1 _x3 _x4 _x5 _x7 h1 h0 _x15
theorem c13022 (_x21 : p false 5 6) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c554 h _x6 t _x8 _x10 _x19 _x20
  have h1 : ¬ p false 0 5 := fun t => c620 h _x6 t _x19 _x16 _x8 _x11
  have h2 : ¬ p false 0 4 := fun t => c594 h _x6 t _x16 _x8 _x10 _x21
  have h3 : ¬ p false 2 3 := fun t => c13021 h t h2 _x21 h0 _x10 h1 _x11 _x15 _x1 _x19 _x20 _x7 _x8
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c935 h _x1 h0 h2 h1 _x7 h3 t _x15)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c934 h _x1 h0 h2 h1 _x7 h3 t _x15)
  exact c802 h _x11 _x8 _x16 h4 h5 _x21
theorem c13023 (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c794 h _x11 _x8 _x12 t _x19 _x20
  have h1 : ¬ p false 2 4 := fun t => c854 h _x11 _x10 _x17 _x12 t _x20
  exact c933 h _x1 _x3 _x4 _x5 _x7 h1 h0 _x15
theorem c13024 (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h2 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 2 6 := fun t => c12993 h t _x25 _x1 _x37 _x7 _x29 _x27
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c13010 h t h8 _x25 _x1 h1 h2 _x37 h4 _x7 _x29 h7
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c620 h h7 t h1 h3 h6 h11
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c13016 h t _x25 _x1 _x37 _x7 _x29 _x27)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c13020 h t _x25 _x1 _x37 _x7 _x29 _x27)
  have h16 : ¬ p false 0 3 := fun t => c554 h h7 t h6 h15 h1 h4
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p false 5 6 := fun t => c13022 h t h15 h11 h8 _x1 h1 h3 h4 _x7 h6 h7
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 1 4 := fun t => c469 h h13 _x25 t h5 h9 h19
  have h21 : ¬ p true 3 6 := fun t => c265 h h13 h0 h5 h14 t h19
  have h22 : ¬ p true 3 5 := fun t => c273 h h17 h0 h5 h9 h19 t
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h26 : ¬ p false 0 4 := fun t => c602 h h7 t h1 h15 h6 h24
  have h27 : ¬ p false 2 3 := fun t => c13023 h t h26 h25 h16 h15 h12 h11 h8 _x1 h1 h4 _x7 h6
  have h28 : p false 2 4 := Classical.byContradiction (fun t => c935 h _x1 h16 h26 h12 _x7 h27 t h8)
  have h29 : p false 2 5 := Classical.byContradiction (fun t => c934 h _x1 h16 h26 h12 _x7 h27 t h8)
  exact c830 h h11 h23 h28 h29 h25 h24
theorem c13025 (_x3 : p false 0 3) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 3 5 := fun t => c724 h _x6 _x4 _x19 t _x12 _x15
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 3 6 := fun t => c319 h h0 _x23 h1 _x32 t h3
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c722 h _x6 _x4 _x19 t _x12 h5
  have h7 : ¬ p false 5 6 := fun t => c680 h _x4 _x3 _x12 _x15 t _x19
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p false 2 4 := fun t => c12267 h _x3 t h7 _x4 _x16 _x5 h6 _x15 _x1 _x7 _x8 _x6
  have h10 : ¬ p true 2 4 := fun t => c445 h h0 _x23 t _x30 _x32 h8
  exact c13 h h9 h10
theorem c13026 (_x12 : p false 2 3) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 3 5 := fun t => c724 h h4 h1 _x19 t _x12 _x15
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c319 h h0 _x23 h3 _x32 t h6
  have h8 : ¬ p false 0 3 := fun t => c13025 h t _x12 _x30 _x5 _x32 _x15 h1 _x1 _x19 _x23 h2 _x7 _x8 h4
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c321 h h9 _x23 h3 _x32 t h6
  have h11 : ¬ p true 2 4 := fun t => c93 h h9 _x23 t _x30 _x31 h6
  have h12 : ¬ p true 4 5 := fun t => c77 h h9 _x23 h3 _x30 t h6
  exact c1843 h _x25 h11 _x37 h12 _x27 _x36 h7 h10
theorem c13027 (_x42 : p true 5 6) (_x3 : p false 0 3) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c309 h _x23 _x22 _x32 _x42 t _x33
  have h1 : ¬ p true 2 4 := fun t => c445 h _x26 _x23 t _x30 _x32 _x42
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c694 h _x6 _x3 h2 _x19 h3 _x15
theorem c13028 (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 3 6 := fun t => c329 h _x26 h1 h2 t _x32 h0
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 2 5 := fun t => c686 h h7 _x3 h6 _x19 t _x15
  have h9 : ¬ p true 5 6 := fun t => c13027 h t _x3 h2 _x30 _x26 _x32 _x15 h5 _x19 h1 h7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c550 h h7 _x3 _x8 t _x19 h10
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c7454 h _x1 _x3 h8 _x10 _x12 _x2 h4 _x19 h10 t h11)
  have h13 : ¬ p true 4 5 := fun t => c12931 h h12 _x36 _x32 _x25 _x15 _x1 _x12 h10 t h1 _x37 _x20 _x28 _x8 _x27
  have h14 : ¬ p false 3 5 := fun t => c696 h h4 _x3 t h10 _x15 h12
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c1843 h _x25 t _x37 h13 _x27 _x36 h3 h9)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  exact c47 h _x26 h5 _x30 h15 h2 h16
theorem c13029 (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 3 := fun t => c13026 h t _x30 _x5 _x36 h1 _x32 _x15 _x25 _x1 _x19 h2 _x37 _x7 _x8 _x27
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c329 h h0 h2 h5 t _x32 h1
  have h7 : ¬ p false 0 3 := fun t => c13028 h t h4 _x30 h0 _x36 _x10 _x32 _x15 _x25 _x1 _x19 _x2 _x37 _x20 h3 _x8 _x27
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c357 h h0 h8 h5 h3 _x32 t
  have h10 : ¬ p true 4 5 := fun t => c115 h h0 h8 h5 h3 _x30 t
  have h11 : ¬ p true 2 4 := fun t => c119 h h0 h8 h5 t _x30 h1
  exact c1843 h _x25 h11 _x37 h10 _x27 _x36 h6 h9
theorem c13030 (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 2 3 := fun t => c252 h _x6 h0 h2 h1 t _x15
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c329 h _x26 _x23 h4 t _x32 _x31
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 2 4 := fun t => c230 h _x6 _x3 h1 h2 t _x15
  have h9 : ¬ p false 5 6 := fun t => c550 h _x6 _x3 h1 h2 _x19 t
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : ¬ p true 4 5 := fun t => c12835 h _x1 h4 _x32 h9 t _x23 _x16 _x20 _x7 _x29 _x6
  have h13 : ¬ p true 4 6 := fun t => c449 h _x26 _x23 h10 t _x32 _x31
  have h14 : ¬ p true 3 5 := fun t => c309 h _x23 h6 _x32 h11 t h4
  have h15 : ¬ p true 0 3 := fun t => c357 h _x26 t h4 h7 _x32 h11
  exact c1649 h h15 _x29 h14 h5 _x25 _x30 h12 h13
theorem c13031 (_x5 : ¬ p false 0 5) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p true 0 4 := fun t => c13024 h t _x1 _x37 _x7 _x29 _x27
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h13 : ¬ p true 1 4 := fun t => c13029 h t _x5 _x36 _x10 _x32 _x15 h1 _x1 h4 h5 _x37 h8 _x7 h10 _x27
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c252 h h11 h2 h14 h10 t _x15
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c329 h h12 h6 h16 t _x32 h0
  have h18 : ¬ p false 0 3 := fun t => c13030 h t h13 h12 h0 _x32 _x15 h1 _x1 h4 h6 h7 h8 _x7 _x29 h11
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c357 h h12 h19 h16 h9 _x32 t
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c1848 h h1 h13 _x37 t _x27 _x36 h17 h20)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c1858 h h1 h13 t _x37 _x27 _x36 h17 h20)
  exact c67 h h19 h3 h0 h21 h22 h16
theorem c13032 (_x42 : p true 5 6) (_x26 : ¬ p true 0 5) (_x14 : ¬ p false 2 5) (_x30 : p true 1 4) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 3 5 := fun t => c309 h h4 h3 _x32 _x42 t h1
  have h8 : ¬ p true 3 6 := fun t => c12800 h t _x30 _x26 h2 _x32 h3 _x42 h1 h0 _x37 _x27
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : ¬ p false 2 4 := fun t => c736 h h6 _x5 h9 h5 t _x15
  exact c11934 h _x2 _x10 _x5 _x12 _x20 h10 _x4 _x1 _x14 h9 h11 h6
theorem c13033 (_x3 : p false 0 3) (_x30 : p true 1 4) (_x5 : p false 0 5) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 2 3 := fun t => c740 h h1 _x5 _x19 h0 t _x15
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 2 5 := fun t => c686 h h1 _x3 h0 _x19 t _x15
  have h5 : ¬ p true 0 5 := fun t => c13028 h _x3 h2 _x30 t _x36 _x10 _x32 _x15 _x25 _x1 _x19 _x2 _x37 _x20 _x28 _x8 _x27
  have h6 : ¬ p true 5 6 := fun t => c13032 h t h5 h4 _x30 h2 _x5 _x10 _x32 _x15 h3 _x1 _x2 _x37 _x20 _x27
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c552 h _x5 _x3 _x8 t _x20 h7
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c7454 h _x1 _x3 h4 _x10 h2 _x2 h3 _x19 h7 t h8)
  exact c684 h _x5 _x3 h0 h9 _x15 h7
theorem c13036 (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 3 := fun t => c740 h h2 _x5 _x19 h1 t _x15
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 4 5 := fun t => c57 h _x23 h7 _x30 t _x38 h4
  have h9 : ¬ p true 2 4 := fun t => c93 h h0 _x23 t _x30 h5 _x38
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c1843 h _x25 h9 _x37 h8 _x27 _x36 t _x42)
  have h12 : ¬ p false 3 5 := fun t => c736 h h2 _x5 t h1 h10 _x15
  have h13 : ¬ p false 3 6 := fun t => c11200 h h1 t h6 h11 _x19 _x32 h7 _x15 _x38 _x5
  exact c1224 h _x1 _x7 _x10 _x11 _x3 h3 h12 h13
theorem c13037 (_x17 : p false 3 5) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c620 h _x6 _x5 _x19 _x16 _x8 t
  have h1 : ¬ p false 2 4 := fun t => c736 h _x6 _x5 _x17 _x16 t _x15
  have h2 : ¬ p false 1 4 := fun t => c614 h _x6 _x5 _x17 _x8 t _x20
  have h3 : ¬ p false 2 5 := fun t => c718 h _x6 _x4 _x16 _x17 t _x15
  exact c11479 h h0 _x10 _x1 _x16 h3 h2 _x2 _x19 h1 _x6 _x5
theorem c13038 (_x30 : p true 1 4) (_x5 : p false 0 5) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 2 3 := fun t => c740 h h1 _x5 _x19 h0 t _x15
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 3 5 := fun t => c13037 h t _x5 _x10 _x15 h6 _x1 _x19 _x2 h0 _x20 _x8 h1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c309 h h4 h5 _x32 t h8 h3
  have h10 : ¬ p false 1 6 := fun t => c620 h h1 _x5 _x19 h0 _x8 t
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 0 3 := fun t => c13033 h t _x30 _x5 _x36 _x10 _x32 _x15 _x25 _x1 _x19 _x2 _x37 _x20 h11 _x8 _x27
  exact c13036 h h8 h9 h12 _x30 h10 _x5 _x36 _x10 _x32 _x15 _x25 _x1 _x19 h4 _x37 _x7 _x27
theorem c13039 (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c13024 h t _x1 _x37 _x7 _x29 _x27
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h4 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c13031 h t _x36 _x10 _x32 _x15 _x1 _x37 _x7 _x29 _x27)
  have h11 : ¬ p false 2 3 := fun t => c740 h h9 h10 h3 h6 t _x15
  have h12 : ¬ p false 1 6 := fun t => c620 h h9 h10 h3 h6 h8 t
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : ¬ p false 3 5 := fun t => c13037 h t h10 _x10 _x15 h1 _x1 h3 h4 h6 h7 h8 h9
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c309 h h5 h2 _x32 t h15 h13
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p true 1 4 := fun t => c13038 h t h10 _x36 _x10 _x32 _x15 h0 _x1 h3 h4 _x37 h7 _x7 h8 _x27
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 3 6 := fun t => c618 h h9 h10 h3 h19 h8 t
  have h21 : ¬ p false 0 3 := fun t => c552 h h10 t h8 h19 h7 h17
  exact c1224 h _x1 _x7 _x10 h12 h21 h11 h14 h20
theorem c13040 (_x3 : p false 0 3) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 2 5 := fun t => c686 h _x6 _x3 _x16 _x19 t _x15
  have h4 : ¬ p false 2 3 := fun t => c13025 h _x3 t _x30 _x5 _x32 _x15 _x4 _x1 _x19 h2 _x16 _x7 _x8 _x6
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c299 h h0 h1 _x32 _x36 h5 t
  have h7 : ¬ p true 5 6 := fun t => c13027 h t _x3 h5 _x30 h0 _x32 _x15 h1 _x19 h2 _x6
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : ¬ p false 2 4 := fun t => c694 h _x6 _x3 h8 _x19 t _x15
  have h11 : ¬ p false 1 4 := fun t => c586 h _x6 _x4 t _x8 h8 h9
  exact c7454 h _x1 _x3 h3 _x10 h4 _x2 _x4 _x19 h9 h10 h11
theorem c13041 (_x24 : p true 0 3) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c361 h _x26 _x24 t _x36 _x32 _x31
  have h1 : ¬ p true 3 5 := fun t => c341 h _x24 _x23 _x36 _x32 _x31 t
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  exact c724 h _x6 _x4 _x19 h3 h2 _x15
theorem c13042 (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 0 3 := fun t => c13041 h t h4 _x36 h0 _x32 _x15 h1 _x19 h2 _x6
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c13030 h h6 t h4 h0 _x32 _x15 _x25 _x1 _x19 h2 _x16 _x20 _x7 _x29 _x6)
  exact c13040 h h6 h7 _x5 _x36 _x10 _x32 _x15 h1 _x1 _x19 _x2 _x16 _x7 h3 _x6
theorem c13043 (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c13024 h t _x1 _x37 _x7 _x29 _x27
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h4 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c13039 h t _x10 _x32 _x15 _x1 _x37 _x7 _x29 _x27)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c13042 h t h11 _x10 _x32 _x15 h0 _x1 h3 h4 h6 h7 _x7 _x29 h9)
  have h13 : ¬ p false 2 3 := fun t => c740 h h9 h12 h3 h6 t _x15
  have h14 : ¬ p false 3 5 := fun t => c13037 h t h12 _x10 _x15 h1 _x1 h3 h4 h6 h7 h8 h9
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : ¬ p true 5 6 := fun t => c309 h h5 h2 _x32 t h16 h15
  have h18 : ¬ p true 0 3 := fun t => c341 h t h5 h11 _x32 h10 h16
  have h19 : ¬ p true 3 6 := fun t => c293 h h5 h2 h10 h16 t h11
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h23 : ¬ p false 2 4 := fun t => c684 h h12 h21 h6 t _x15 h20
  have h24 : ¬ p false 2 5 := fun t => c686 h h9 h21 h6 h3 t _x15
  exact c12133 h h3 h23 _x15 h6 h24 h22 h12 h13 _x10 _x1 h8 h9
theorem c13044 (_x32 : p true 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c13024 h t _x1 _x37 _x7 _x29 _x27
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c13043 h t _x32 _x15 _x1 _x37 _x7 _x29 _x27)
  have h9 : ¬ p false 2 5 := fun t => c808 h h8 h6 h4 h5 _x15 t
  have h10 : ¬ p false 0 5 := fun t => c610 h h7 t h8 h6 h4 h5
  have h11 : ¬ p false 2 3 := fun t => c798 h h8 h6 t _x15 h5 h3
  have h12 : ¬ p false 3 6 := fun t => c602 h h7 h1 h3 h8 h6 t
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  exact c303 h h14 h2 _x32 h16 h15 h13
theorem c13045 (_x3 : p false 0 3) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 3 5 := fun t => c604 h _x6 _x4 _x19 t h0 h1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 2 5 := fun t => c806 h h1 h0 h4 _x19 t _x15
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c620 h _x6 t _x19 h4 h0 h1
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 h0 h1 _x15 t
  have h11 : ¬ p false 5 6 := fun t => c560 h _x4 _x3 h0 h1 t _x19
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c1535 h _x2 _x7 t h10 h7 _x10 h2 h11)
  have h15 : ¬ p true 4 6 := fun t => c385 h h8 _x22 h9 h12 t h13
  have h16 : ¬ p false 1 4 := fun t => c252 h _x6 _x4 t h0 h14 _x15
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c47 h h8 _x22 h17 h12 t h3
  exact c7163 h h6 h15 _x37 _x32 h18 _x36 h12 _x29 h13 _x22 h17 h3
theorem c13046 (_x30 : p true 1 4) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c49 h _x24 _x22 _x30 t _x35 _x38
  have h1 : ¬ p true 4 5 := fun t => c77 h _x24 _x23 _x28 _x30 t _x38
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c1846 h _x25 h0 _x37 h1 _x27 _x32 _x36 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c9239 h h0 _x25 _x23 t _x27 _x36 _x32 _x38 _x35 _x22 h1)
  exact c269 h _x24 _x22 _x28 _x35 h3 h2
theorem c13047 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 2 3 := fun t => c252 h h1 h0 h2 _x8 t _x15
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c12861 h _x24 _x25 _x15 _x22 h4 _x32 _x42 t _x23 _x37 _x20 _x28 _x8 _x27
  have h6 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 _x35 _x42 t
  exact c1851 h _x25 _x30 _x37 h5 _x27 _x32 _x36 h6
theorem c13048 (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 0 4 := fun t => c13024 h t _x1 _x37 _x7 _x29 _x27
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 1 6 := fun t => c13044 h t _x15 _x1 _x37 _x7 _x29 _x27
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c604 h h5 h3 h4 t h1 h7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 2 5 := fun t => c806 h h7 h1 h10 h4 t _x15
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : ¬ p false 0 3 := fun t => c13045 h t _x36 _x10 h6 _x15 h3 h13 h4 h14 _x37 _x7 _x29 h5
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 1 4 := fun t => c13046 h t h19 _x36 h9 h12 h6 h2 h13 h15 _x37 h17 _x27
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c252 h h5 h3 h21 h1 t _x15
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p true 5 6 := fun t => c13047 h t h20 h19 _x36 h12 h6 _x15 h2 h13 h15 _x37 h16 h17 h1 _x27
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c1850 h h2 h20 _x37 t _x27 h6 _x36 h24)
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c1860 h h2 h20 t _x37 _x27 h6 _x36 h24)
  exact c67 h h19 h13 h0 h25 h26 h23
theorem c13049 (_x3 : p false 0 3) (_x36 : p true 2 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 3 5 := fun t => c604 h _x6 _x4 _x19 t _x8 _x11
  have h2 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 _x8 _x11 _x15 t
  have h3 : ¬ p false 5 6 := fun t => c560 h _x4 _x3 _x8 _x11 t _x19
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c1535 h _x2 _x7 t h2 _x5 _x10 h1 h3)
  have h7 : ¬ p true 1 4 := fun t => c397 h h0 _x22 t h4 _x36 h5
  have h8 : ¬ p false 1 4 := fun t => c252 h _x6 _x4 t _x8 h6 _x15
  exact c9 h h8 h7
theorem c13050 (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c49 h _x24 _x22 _x30 t _x35 _x38
  have h1 : ¬ p true 4 5 := fun t => c77 h _x24 _x23 _x28 _x30 t _x38
  exact c1844 h _x25 h0 _x37 h1 _x27 _x32 _x39 _x42
theorem c13051 (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c13050 h t _x42 _x24 _x39 _x38 _x35 _x32 _x25 _x22 _x23 _x37 _x28 _x27
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c1849 h _x25 h0 _x37 t _x27 _x32 _x39 _x42)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c1859 h _x25 h0 t _x37 _x27 _x32 _x39 _x42)
  exact c29 h _x24 _x22 _x28 h2 h1 _x38
theorem c13052 (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 0 4 := fun t => c13024 h t _x1 _x37 _x7 _x29 _x27
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 1 6 := fun t => c13044 h t _x15 _x1 _x37 _x7 _x29 _x27
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c604 h h4 h2 h3 t h0 h6
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 2 5 := fun t => c806 h h6 h0 h9 h3 t _x15
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p false 0 5 := fun t => c620 h h4 t h3 h9 h0 h6
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c13048 h t _x10 _x15 _x1 _x37 _x7 _x29 _x27)
  have h19 : ¬ p true 3 6 := fun t => c271 h h13 h14 h17 h18 t h8
  have h20 : ¬ p false 0 3 := fun t => c13049 h t h18 _x10 h12 h6 _x15 h2 h14 h3 h15 _x7 h0 h4
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : ¬ p true 5 6 := fun t => c273 h h21 h14 h17 h18 t h8
  exact c13051 h h22 h21 _x27 h19 h8 h11 h5 h1 h14 h16 _x37 h17
theorem c13053 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c13024 h t _x1 _x37 _x7 _x29 _x27
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 1 6 := fun t => c13044 h t _x15 _x1 _x37 _x7 _x29 _x27
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c806 h h10 h7 h4 h3 t _x15
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c13052 h t _x15 _x1 _x37 _x7 _x29 _x27)
  have h14 : ¬ p false 0 3 := fun t => c554 h h8 t h7 h13 h3 h5
  have h15 : ¬ p false 5 6 := fun t => c594 h h8 h1 h4 h7 h13 t
  have h16 : ¬ p false 3 6 := fun t => c602 h h8 h1 h3 h13 h7 t
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  exact c269 h h17 h2 h6 h12 h18 h19
theorem c13054 (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c319 h _x26 _x23 _x28 _x32 t _x38
  have h1 : ¬ p true 0 3 := fun t => c341 h t _x23 _x36 _x32 _x31 _x38
  have h2 : ¬ p true 2 3 := fun t => c309 h _x23 _x22 _x32 _x42 _x38 t
  exact c1653 h h1 _x29 h2 h0 _x25 _x34 _x40 _x41
theorem c13055 (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1658 h _x24 _x29 t _x38 _x25 _x34 _x40 _x41)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1648 h _x24 _x29 _x38 t _x25 _x34 _x40 _x41)
  exact c329 h _x26 _x23 h0 h1 _x32 _x31
theorem c13056 (_x26 : p true 0 5) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c401 h _x23 _x22 _x30 t _x42 _x36
  have h1 : ¬ p true 4 6 := fun t => c463 h _x26 _x23 _x36 t _x30 _x31
  have h2 : ¬ p true 2 4 := fun t => c397 h _x26 _x22 _x30 t _x36 _x42
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 3 5 := fun t => c13054 h t h2 h1 _x26 h0 _x42 _x31 _x32 _x36 _x25 _x22 _x23 _x28 _x29
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c690 h _x6 _x3 h5 t h3 _x20
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c13055 h t h4 h2 h1 _x26 h0 _x31 _x32 _x25 _x23 _x29)
  have h9 : ¬ p true 2 3 := fun t => c361 h _x26 h8 t _x36 _x32 _x31
  have h10 : ¬ p true 3 6 := fun t => c367 h _x26 h8 t _x32 _x28 h7
  exact c1638 h _x29 h9 h4 h10 _x25 h2 h0 h1
theorem c13057 (_x38 : p true 3 5) (_x5 : p false 0 5) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p true 3 6 := fun t => c293 h h0 _x22 _x31 _x38 t _x36
  have h2 : ¬ p true 2 3 := fun t => c309 h h0 _x22 _x32 _x42 _x38 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h5 : ¬ p false 1 4 := fun t => c618 h _x6 _x5 _x19 t _x8 h3
  have h6 : ¬ p false 2 5 := fun t => c722 h _x6 _x4 _x19 t h4 h3
  have h7 : ¬ p false 2 4 := fun t => c738 h _x6 _x5 _x19 t h4 h3
  exact c11481 h _x16 _x20 h3 _x3 h6 h5 _x2 _x19 h7 _x6 _x5
theorem c13058 (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  exact c7932 h h0 _x29 _x9 _x17
theorem c13060 (_x39 : p true 3 6) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c8000 h _x1 t _x39 _x29 _x9 _x17)
  exact c10284 h h0 _x29
theorem c13061 (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c7978 h _x41 t _x39 _x29 _x9 _x17)
  exact c10284 h h0 _x29
theorem c13062 (_x39 : p true 3 6) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c7943 h _x23 t _x39 _x29 _x9 _x17)
  exact c10284 h h0 _x29
theorem c13065 (_x36 : p true 2 6) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : ¬ p true 1 2) (_x16 : ¬ p false 3 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c5946 h _x36 _x28 _x34 _x16 _x23 _x17 t _x29
  exact c11418 h _x17 h0 _x29
theorem c13066 (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x16 : ¬ p false 3 4) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c8845 h t _x16 _x29 _x31 _x30 _x23 _x6 _x40
  exact c19 h h0 _x40
theorem c13067 (_x4 : p false 0 4) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c8501 h _x21 _x17 t _x4 _x2 _x13 _x10 _x29
  exact c6727 h _x17 h0 _x29
theorem c13069 (_x15 : p false 2 6) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c2364 h _x8 t _x4 _x14 _x15 _x2 _x7 _x1 _x16)
  exact c98 h _x4 _x2 _x14 h0 _x8 _x16
theorem c13075 (_x13 : p false 2 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x9 : p false 1 4) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c8693 h _x14 _x3 _x9 _x17 t _x18 _x13 _x12 _x10)
  exact c120 h h0 _x3 _x12 _x14 _x10 _x9
theorem c13076 (_x24 : p true 0 3) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c11561 h _x24 _x41 t _x1 _x14 _x30 _x23 _x27 _x29
  exact c11931 h h0 _x27 _x29
theorem c13077 (_x13 : p false 2 4) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x18 : p false 3 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11171 h _x14 _x18 _x5 _x6 _x2 t _x17 _x7 _x13)
  exact c266 h _x6 h0 _x7 _x14 _x17 _x18
theorem c13079 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x9 : p false 1 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c2150 h _x10 t _x3 _x11 _x6 _x2 _x12 _x8 _x9 _x15)
  exact c372 h _x6 h0 _x10 _x8 _x12 _x15
theorem c13080 (_x19 : p false 4 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c1962 h _x19 t _x1 _x6 _x4 _x3 _x12 _x8 _x7 _x13)
  exact c34 h h0 _x1 _x8 _x12 _x13 _x19
theorem c13082 (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c4325 h _x28 _x39 _x40 _x29 _x34 _x37 _x41 _x38 _x42 t
  exact c11779 h _x40 h0 _x29
theorem c13083 (_x18 : p false 3 6) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c3838 h _x18 _x12 t _x21 _x14 _x7 _x6 _x4 _x3 _x1)
  exact c274 h _x6 _x1 h0 _x12 _x14 _x21
theorem c13084 (_x36 : p true 2 6) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4192 h _x31 t _x34 _x32 _x37 _x40 _x29 _x36 _x42 _x27)
  exact c595 h _x27 h0 _x37 _x29 _x31 _x42
theorem c13086 (_x31 : p true 1 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x42 : p true 5 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c4409 h _x31 _x32 _x29 _x28 t _x42 _x41 _x34 _x37 _x26)
  exact c755 h _x32 _x28 _x34 _x37 h0 _x42
theorem c13087 (_x41 : p true 4 6) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x32 : p true 1 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4706 h _x34 _x28 _x41 _x32 _x42 _x39 _x40 t _x37 _x26)
  exact c10284 h _x26 h0
theorem c13089 (_x11 : p false 1 6) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c5863 h _x2 _x25 _x37 _x20 t _x5 _x9 _x13 _x11 _x29
  exact c11192 h _x13 h0 _x29
theorem c13090 (_x19 : p false 4 5) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x10 : p false 1 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c5444 h _x14 _x4 t _x10 _x9 _x6 _x19 _x1 _x7 _x12)
  exact c482 h _x6 _x4 _x19 _x10 _x7 h0
theorem c13092 (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x21 : ¬ p false 5 6) (_x4 : ¬ p false 0 4) (_x29 : p true 1 3) (_x17 : ¬ p false 3 5) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x22 : ¬ p true 0 1) : False := by
  have h0 : ¬ p true 0 6 := fun t => c6699 h _x31 _x4 _x21 _x5 _x22 _x12 _x23 _x17 t _x29
  exact c11418 h _x17 h0 _x29
theorem c13095 (_x5 : p false 0 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x20 : p false 4 6) (_x16 : p false 3 4) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c7528 h _x5 _x12 _x16 _x2 _x4 _x3 _x20 _x15 _x18 t)
  exact c662 h _x5 _x2 _x15 _x20 _x16 h0
theorem c13096 (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) : False := by
  have h0 : ¬ p true 1 3 := fun t => c6931 h _x8 _x9 _x4 _x20 _x12 _x3 t _x19 _x35 _x32
  exact c8 h _x8 h0
theorem c13100 (_x13 : p false 2 4) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c11187 h _x21 _x11 _x15 t _x17 _x1 _x12 _x7 _x13 _x5)
  exact c418 h _x5 _x1 _x11 _x15 _x13 h0
theorem c13101 (_x24 : p true 0 3) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x4 : ¬ p false 0 4) (_x7 : ¬ p false 1 2) (_x39 : ¬ p true 3 6) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c11868 h _x39 _x4 t _x2 _x41 _x19 _x7 _x24 _x27 _x29
  exact c4 h _x4 h0
theorem c13103 (_x32 : p true 1 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c11148 h _x32 t _x25 _x31 _x40 _x37 _x36 _x33 _x34 _x29)
  exact c179 h _x25 h0 _x32 _x36 _x33 _x37
theorem c13104 (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c2260 h _x33 _x32 _x35 t _x34 _x27 _x30 _x37 _x39 _x41 _x42)
  exact c825 h _x30 h0 _x39 _x42 _x35 _x34
theorem c13106 (_x9 : p false 1 4) (_x12 : p false 2 3) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x21 : ¬ p false 5 6) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c2474 h _x21 _x15 t _x2 _x20 _x17 _x12 _x9 _x16 _x8 _x11)
  exact c224 h h0 _x2 _x15 _x20 _x9 _x8
theorem c13109 (_x8 : p false 1 3) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x6 : ¬ p false 0 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x7 : p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c2347 h _x5 t _x3 _x4 _x6 _x13 _x8 _x7 _x12 _x1 _x16)
  exact c38 h _x5 _x1 _x8 _x16 _x13 h0
theorem c13110 (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3149 h t _x24 _x22 _x32 _x37 _x31 _x42 _x39 _x41 _x35 _x29)
  exact c10284 h h0 _x29
theorem c13118 (_x31 : p true 1 5) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x40 : p true 4 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c4555 h _x39 _x30 _x33 _x24 _x32 _x31 _x40 _x35 t _x37 _x26)
  exact c853 h _x32 _x31 _x35 h0 _x37 _x39
theorem c13120 (_x27 : p true 0 6) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c4283 h _x33 t _x29 _x31 _x37 _x41 _x34 _x36 _x35 _x42 _x27)
  exact c351 h _x27 h0 _x29 _x31 _x35 _x36
theorem c13122 (_x39 : p true 3 6) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c3854 h _x34 _x36 _x38 _x39 _x32 _x37 _x33 _x30 t _x35 _x28)
  exact c827 h _x32 _x30 _x34 _x33 _x38 h0
theorem c13126 (_x24 : p true 0 3) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c6376 h _x22 _x42 t _x28 _x36 _x24 _x40 _x35 _x33 _x38 _x27)
  exact c25 h h0 _x22 _x28 _x33 _x38 _x40
theorem c13127 (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c6759 h _x41 _x24 _x36 _x22 _x40 t _x31 _x37 _x30 _x27 _x29)
  exact c225 h _x24 h0 _x36 _x41 _x30 _x29
theorem c13130 (_x14 : p false 2 5) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c7075 h _x5 _x10 _x8 _x19 _x3 _x16 _x12 _x4 t _x14 _x18)
  exact c36 h _x4 h0 _x8 _x12 _x14 _x19
theorem c13132 (_x15 : p false 2 6) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6891 h _x6 _x19 t _x3 _x5 _x4 _x2 _x20 _x15 _x1 _x16)
  exact c664 h _x3 _x2 _x15 _x20 _x19 h0
theorem c13133 (_x12 : p false 2 3) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c8093 h _x1 _x3 _x11 _x7 _x13 _x6 _x17 _x2 _x12 t _x18)
  exact c238 h _x6 _x3 _x12 _x13 h0 _x11
theorem c13134 (_x14 : p false 2 5) (_x12 : p false 2 3) (_x6 : p false 0 6) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c7504 h _x1 _x20 _x12 _x3 _x10 _x5 _x14 t _x21 _x13 _x6)
  exact c674 h _x6 _x3 _x12 _x14 h0 _x20
theorem c13137 (_x12 : p false 2 3) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x18 : p false 3 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c8811 h _x19 _x3 _x1 _x18 t _x11 _x17 _x7 _x21 _x12 _x10)
  exact c758 h _x11 _x7 h0 _x19 _x17 _x18
theorem c13145 (_x4 : p false 0 4) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9795 h _x21 _x4 _x15 _x12 _x13 t _x3 _x2 _x17 _x18 _x20)
  exact c676 h _x4 _x3 _x12 h0 _x21 _x20
theorem c13154 (_x34 : p true 2 4) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11379 h _x24 _x25 _x31 _x35 t _x27 _x38 _x22 _x36 _x28 _x34)
  exact c29 h _x24 _x22 _x28 _x34 h0 _x38
theorem c13156 (_x2 : p false 0 2) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11737 h _x15 _x3 t _x18 _x2 _x7 _x19 _x17 _x13 _x6 _x5)
  exact c270 h _x5 h0 _x7 _x15 _x18 _x17
theorem c13157 (_x36 : p true 2 6) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c12587 h _x40 _x34 _x32 _x36 t _x39 _x37 _x30 _x33 _x41 _x28)
  exact c781 h _x30 _x28 _x36 _x39 h0 _x40
theorem c13161 (_x8 : p false 1 3) (_x22 : ¬ p true 0 1) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c2331 h _x24 _x8 _x35 _x33 _x34 _x26 _x22 t _x30 _x36 _x38 _x39
  exact c947 h _x22 _x24 _x26 h0 _x33 _x34 _x35 _x36
theorem c13162 (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1971 h _x17 _x10 _x13 _x14 t _x1 _x6 _x4 _x3 _x12 _x8 _x7)
  exact c13080 h h0 _x3 _x12 _x13 _x8 _x7 _x4 _x1 _x6
theorem c13164 (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x29 : p true 1 3) (_x23 : ¬ p true 0 2) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3624 h t _x23 _x22 _x39 _x31 _x40 _x34 _x32 _x29 _x42 _x36 _x35)
  exact c10284 h h0 _x29
theorem c13166 (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c3783 h _x31 t _x28 _x37 _x34 _x36 _x30 _x39 _x33 _x32 _x42 _x35)
  exact c13122 h _x39 _x32 _x33 h0 _x37 _x28 _x34 _x30 _x35 _x36
theorem c13167 (_x35 : ¬ p true 2 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x39 : p true 3 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c3787 h _x40 t _x28 _x37 _x34 _x36 _x30 _x39 _x33 _x32 _x42 _x35)
  exact c13122 h _x39 _x32 _x33 h0 _x37 _x28 _x34 _x30 _x35 _x36
theorem c13172 (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x28 : p true 1 2) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c4284 h _x40 _x23 t _x25 _x33 _x29 _x37 _x28 _x41 _x35 _x38 _x27)
  exact c10284 h h0 _x29
theorem c13175 (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x34 : p true 2 4) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c4263 h _x39 _x23 _x30 _x26 _x22 _x28 t _x40 _x34 _x35 _x38 _x42)
  exact c775 h _x30 _x28 _x35 _x42 _x39 h0
theorem c13178 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c6469 h _x8 _x20 _x5 _x14 t _x4 _x21 _x15 _x18 _x12 _x2 _x17)
  exact c156 h _x4 h0 _x8 _x12 _x15 _x20
theorem c13180 (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x23 : p true 0 2) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c5638 h _x31 _x40 _x39 _x35 _x41 _x42 t _x25 _x36 _x22 _x24 _x23)
  exact c585 h _x25 _x24 _x39 _x42 _x31 h0
theorem c13185 (_x25 : p true 0 4) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x31 : p true 1 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c6215 h _x31 _x42 _x36 _x25 t _x24 _x34 _x40 _x41 _x22 _x38 _x27)
  exact c571 h _x27 _x24 _x38 _x31 h0 _x41
theorem c13187 (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c6336 h _x20 _x5 _x18 t _x21 _x15 _x1 _x3 _x19 _x14 _x12 _x2
  exact c6363 h _x21 _x5 _x18 h0 _x1 _x15 _x20 _x3 _x14 _x12 _x2
theorem c13189 (_x30 : p true 1 4) (_x13 : p false 2 4) (_x25 : ¬ p true 0 4) (_x2 : p false 0 2) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c8009 h _x25 _x42 _x1 _x41 _x2 t _x39 _x28 _x13 _x29 _x30 _x17)
  exact c10284 h h0 _x29
theorem c13191 (_x6 : ¬ p false 0 6) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6702 h _x9 _x11 _x10 _x20 _x19 _x21 _x5 _x1 _x12 _x2 t _x6)
  exact c56 h _x2 _x1 _x9 _x19 h0 _x12
theorem c13197 (_x42 : p true 5 6) (_x27 : ¬ p true 0 6) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c11770 h _x36 _x42 _x27 _x25 t _x31 _x30 _x35 _x34 _x37 _x39 _x29)
  exact c757 h _x31 h0 _x34 _x37 _x39 _x42
theorem c13198 (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c7073 h _x6 _x16 _x12 _x1 _x9 _x10 _x7 _x19 _x4 _x3 _x14 t)
  exact c722 h _x6 _x4 _x19 _x14 _x12 h0
theorem c13199 (_x13 : p false 2 4) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x7 : p false 1 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c8206 h _x12 _x11 _x6 _x9 _x1 _x19 _x2 _x15 t _x13 _x7 _x4)
  exact c182 h _x4 _x1 _x11 h0 _x12 _x13
theorem c13200 (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c7750 h _x1 _x11 _x19 _x21 _x16 _x4 _x15 _x14 _x5 _x6 _x9 t)
  exact c718 h _x6 _x4 _x16 h0 _x14 _x15
theorem c13201 (_x30 : p true 1 4) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x12 : p false 2 3) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x24 : p true 0 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c6587 h _x30 t _x41 _x40 _x37 _x5 _x24 _x22 _x12 _x23 _x38 _x27)
  exact c515 h _x27 _x22 _x30 _x37 _x38 h0
theorem c13203 (_x18 : ¬ p false 3 6) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x11 : p false 1 6) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c7593 h _x3 _x5 _x14 _x10 _x15 _x1 _x21 _x11 _x18 _x2 _x13 t)
  exact c340 h _x3 _x2 _x15 _x11 _x10 h0
theorem c13204 (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c9591 h _x15 t _x21 _x16 _x10 _x14 _x7 _x2 _x4 _x1 _x19 _x20)
  exact c390 h h0 _x1 _x7 _x15 _x20 _x19
theorem c13207 (_x32 : p true 1 6) (_x26 : p true 0 5) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c10149 h _x32 _x24 _x28 _x23 t _x35 _x38 _x22 _x39 _x40 _x41 _x26)
  exact c301 h _x24 _x22 _x32 h0 _x35 _x38
theorem c13220 (_x5 : p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12818 h _x15 _x11 _x5 _x10 _x1 _x21 _x19 t _x2 _x16 _x20 _x7)
  exact c624 h _x5 _x2 h0 _x16 _x20 _x21
theorem c13222 (_x17 : ¬ p false 3 5) (_x39 : p true 3 6) (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c12600 h _x21 _x39 _x17 _x15 _x14 _x16 _x9 _x12 _x3 _x2 _x20 t
  exact c1718 h _x3 _x12 _x16 _x17 h0 _x15 _x20 _x21
theorem c13225 (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x13 : p false 2 4) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12603 h _x13 _x18 t _x15 _x16 _x9 _x12 _x3 _x4 _x10 _x1 _x6)
  exact c414 h _x4 _x1 _x10 h0 _x15 _x13
theorem c13227 (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10573 h _x16 _x15 _x2 _x18 _x17 _x1 _x9 _x7 _x12 t _x6 _x5)
  exact c50 h _x5 _x1 _x9 _x16 _x12 h0
theorem c13228 (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c11925 h _x15 _x20 _x1 _x4 _x10 t _x7 _x3 _x17 _x13 _x6 _x5)
  exact c270 h _x5 _x1 _x7 _x15 h0 _x17
theorem c13229 (_x5 : p false 0 5) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x13 : ¬ p false 2 4) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c2157 h _x12 _x13 _x5 _x20 _x19 _x14 _x11 _x10 t _x1 _x4 _x6 _x2)
  exact c358 h _x6 h0 _x12 _x14 _x10 _x11
theorem c13235 (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3281 h _x24 t _x33 _x39 _x34 _x31 _x37 _x36 _x32 _x42 _x40 _x30 _x35)
  exact c567 h h0 _x24 _x37 _x40 _x31 _x32
theorem c13252 (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x6 : p false 0 6) (_x3 : p false 0 3) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c7351 h _x14 _x2 _x19 t _x4 _x10 _x11 _x21 _x3 _x18 _x13 _x6 _x17)
  exact c560 h _x4 _x3 h0 _x11 _x21 _x19
theorem c13253 (_x39 : p true 3 6) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x32 : p true 1 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7340 h _x32 _x37 _x40 _x24 _x35 _x27 _x25 _x31 _x39 _x36 t _x34 _x38)
  exact c759 h _x32 h0 _x34 _x40 _x38 _x39
theorem c13258 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x31 : p true 1 5) (_x23 : p true 0 2) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x14 : p false 2 5) (_x29 : p true 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c8081 h _x21 _x7 _x23 _x14 t _x15 _x11 _x16 _x18 _x31 _x9 _x29 _x17)
  exact c770 h _x11 _x7 _x14 h0 _x16 _x18
theorem c13261 (_x14 : p false 2 5) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x11 : p false 1 6) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x13 : p false 2 4) (_x31 : p true 1 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9630 h _x18 _x11 _x13 _x4 t _x14 _x17 _x33 _x1 _x31 _x19 _x20 _x26)
  exact c304 h h0 _x1 _x11 _x18 _x17 _x14
theorem c13271 (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c9527 h _x9 t _x4 _x5 _x3 _x18 _x15 _x13 _x17 _x6 _x7 _x14 _x20)
  exact c830 h h0 _x9 _x13 _x14 _x17 _x18
theorem c13274 (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x7 : p false 1 2) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c8842 h _x25 _x38 _x40 _x24 t _x32 _x23 _x7 _x42 _x33 _x31 _x41 _x29
  exact c17 h h0 _x38
theorem c13277 (_x23 : p true 0 2) (_x39 : p true 3 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x26 : ¬ p true 0 5) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c12372 h _x34 _x26 _x42 _x30 _x23 _x39 _x25 _x24 _x37 _x22 _x41 t _x27)
  exact c165 h _x23 _x22 h0 _x39 _x41 _x34
theorem c13287 (_x9 : p false 1 4) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x33 : p true 2 3) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x28 : p true 1 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 6 := fun t => c7038 h _x9 _x39 _x23 t _x34 _x28 _x24 _x33 _x10 _x16 _x41 _x1 _x38 _x6
  exact c18 h h0 _x39
theorem c13294 (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x6 : ¬ p false 0 6) (_x28 : p true 1 2) (_x38 : ¬ p true 3 5) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x21 : p false 5 6) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c8773 h _x40 _x24 _x13 _x37 _x6 _x2 _x38 t _x28 _x21 _x33 _x31 _x41 _x26
  exact c2 h _x2 h0
theorem c13297 (_x14 : p false 2 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x34 : p true 2 4) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12025 h _x2 _x21 t _x18 _x10 _x1 _x20 _x14 _x7 _x3 _x40 _x17 _x13 _x34)
  exact c648 h h0 _x2 _x14 _x17 _x18 _x20
theorem c13304 (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h1 : ¬ p true 0 3 := fun t => c551 h h0 t _x29 _x30 _x40 _x42
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p true 0 4 := fun t => c587 h h0 t _x30 _x29 _x38 _x42
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c4881 h h5 h2 h3 t
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h7
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c623 h h0 h7 h9 t _x40 _x42
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p true 1 2 := fun t => c431 h h0 h7 t _x30 _x40 _x42
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p true 2 6 := fun t => c801 h _x30 _x29 h9 t _x42 _x40
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p true 4 6 := fun t => c203 h h0 h7 h9 _x29 _x30 t
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  exact c152 h h2 h3 h13 h15 h17 h11
theorem c13305 (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c6727 h _x17 _x6 t
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : ¬ p false 2 3 := fun t => c794 h _x11 h1 t _x14 _x19 _x20
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c962 h t _x4 _x5 _x6 h2 _x16 _x17 _x18)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c967 h t _x4 _x5 _x6 h2 _x16 _x17 _x18)
  exact c424 h h3 h4 _x11 _x20 _x19 _x14
theorem c13306 (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : ¬ p false 1 4) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c736 h _x6 h3 t _x16 _x13 _x15
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c11192 h _x13 t h1)
  have h9 : ¬ p true 3 6 := fun t => c519 h h8 h6 h7 h0 h5 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h13 : ¬ p true 0 2 := fun t => c455 h h8 t h11 h0 h7 h12
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c1317 h _x1 _x8 _x9 _x11 _x14 h4 _x19 t)
  exact c636 h h3 h14 _x13 _x16 h10 h15
theorem c13307 (_x30 : p true 1 4) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h1 : ¬ p true 0 1 := fun t => c503 h h0 t _x29 _x37 _x40 _x42
  exact c13304 h h1 _x30 _x40 _x42 _x34 _x38 _x29
theorem c13308 (_x27 : p true 0 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c499 h _x27 t _x40 _x30 _x28 _x36
  have h1 : ¬ p true 0 2 := fun t => c435 h _x27 t _x28 _x31 _x40 _x41
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 0 1 := fun t => c387 h _x27 t _x28 _x35 _x40 _x41
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c471 h _x27 t _x30 _x31 _x35 _x36
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c4881 h h6 t h4 h2
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c363 h _x27 h8 t _x31 _x28 _x36
  have h10 : ¬ p true 2 3 := fun t => c235 h _x27 h8 t _x28 _x30 _x41
  have h11 : ¬ p true 3 4 := fun t => c243 h _x27 h8 t _x30 _x28 _x36
  exact c3310 h h0 h5 h3 h10 _x30 _x31 h11 _x41 h9 _x29 _x35
theorem c13309 (_x26 : p true 0 5) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 2 6 := fun t => c699 h _x26 h3 _x39 t _x34 h2
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  exact c812 h _x9 h1 _x17 _x14 h5 _x20
theorem c13310 (_x42 : p true 5 6) (_x39 : p true 3 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13058 h _x9 t _x29 _x17)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h1 t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 0 4 := fun t => c587 h h2 t h0 _x29 h3 _x42
  have h5 : ¬ p true 0 2 := fun t => c13062 h _x39 _x9 _x29 t _x17
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c13060 h _x39 _x9 _x29 t _x17)
  have h8 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h9 : ¬ p true 4 6 := fun t => c13189 h h0 h1 h4 h6 h8 _x39 _x42 h7 _x29 t _x17
  exact c13061 h _x39 h9 _x29 _x9 _x17
theorem c13311 (_x9 : p false 1 4) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 3 := fun t => c202 h _x6 _x2 _x12 t _x9 _x20
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p false 0 5 := fun t => c494 h _x6 t _x14 _x7 _x9 _x20
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  exact c10284 h h3 h1
theorem c13312 (_x9 : p false 1 4) (_x7 : p false 1 2) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 1 3 := fun t => c1972 h _x1 _x6 _x13 _x4 _x3 _x12 _x9 t _x7
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h1)
  exact c46 h h3 _x1 _x9 _x13 _x12 h4
theorem c13313 (_x24 : p true 0 3) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h1 : ¬ p true 3 5 := fun t => c587 h h0 _x25 _x30 _x29 t _x42
  have h2 : ¬ p true 0 2 := fun t => c223 h _x25 t _x36 _x39 _x29 _x30
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : ¬ p true 2 3 := fun t => c253 h h0 _x25 _x30 _x29 t _x36
  have h5 : ¬ p true 1 2 := fun t => c249 h _x25 _x24 _x39 _x36 t _x30
  have h6 : ¬ p true 1 5 := fun t => c585 h _x25 _x24 _x39 _x42 t _x30
  have h7 : ¬ p true 4 5 := fun t => c551 h h0 _x24 _x29 _x30 t _x42
  exact c1561 h h2 h5 h4 _x34 h3 h6 h1 h7
theorem c13314 (_x26 : p true 0 5) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c491 h t _x26 _x31 _x28 _x34 _x41
  have h1 : ¬ p true 0 1 := fun t => c385 h _x26 t _x28 _x34 _x41 _x42
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c477 h _x26 t _x34 _x28 _x32 _x42
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c449 h _x26 t _x34 _x41 _x32 _x31
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c4881 h h4 t h2 h6
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c12391 h _x26 _x32 h8 t _x34 _x37 _x31 _x41 _x28 _x29 h0
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c12823 h h6 _x37 t _x29 h0)
  have h14 : ¬ p false 2 6 := fun t => c258 h h10 h4 h12 h11 h13 t
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p false 2 5 := fun t => c12419 h _x26 t h8 h6 h15 _x37 _x31 h2 _x41 _x28 _x29 h0
  exact c14 h h16 h9
theorem c13316 (_x30 : p true 1 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c13304 h t _x30 _x40 _x42 _x34 _x38 _x29)
  have h2 : ¬ p true 0 3 := fun t => c551 h h0 t _x29 _x30 _x40 _x42
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c519 h h0 h1 _x30 _x40 _x38 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p true 4 6 := fun t => c507 h h0 h1 _x29 _x38 _x40 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c702 h h5 h3 h7 h10 h8 t
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c275 h h0 h1 _x29 t h12 _x42
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p true 0 2 := fun t => c5792 h h14 _x29 _x38 t
  have h16 : ¬ p true 0 4 := fun t => c587 h h0 t _x30 _x29 _x38 _x42
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p true 3 4 := fun t => c13307 h _x30 t _x40 _x42 _x34 _x38 _x29
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p true 2 6 := fun t => c399 h h0 h1 _x30 _x40 h12 t
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h22 : ¬ p false 0 2 := fun t => c13095 h h5 h21 t h3 h7 h17 h14 h10 h19
  exact c2 h h22 h15
theorem c13318 (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11679 h _x33 _x35 _x29 _x32 _x28 _x42 _x37 _x36 t _x41 _x34)
  have h1 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 _x36 _x41 h0 t
  exact c3819 h _x36 h1 _x28 _x35 _x37 _x33 _x34 _x29 _x32 _x41 _x42
theorem c13320 (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c13058 h _x9 _x13 t _x17
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c1784 h _x4 _x9 _x13 t _x5 _x10 _x17 _x21)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c1779 h _x4 _x9 _x13 t _x5 _x10 _x17 _x21)
  exact c190 h _x6 _x2 _x7 h1 h2 h3
theorem c13321 (_x21 : p false 5 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c400 h _x2 _x1 t _x19 _x21 _x15
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p false 1 2 := fun t => c392 h _x4 _x1 t _x15 _x21 _x19
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c7932 h h5 t h0 _x17
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c36 h _x4 _x1 h7 t _x14 _x19
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p false 3 6 := fun t => c284 h _x2 _x1 h7 t _x21 _x14
  have h11 : ¬ p false 1 6 := fun t => c420 h _x4 _x1 t _x15 _x14 _x19
  have h12 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 h7 t _x19 _x14
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c1212 h h4 h0 t h11 h8 h12 _x17 h10)
  have h14 : ¬ p false 4 6 := fun t => c412 h _x2 _x1 h13 _x19 t _x15
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c12692 h h14 h4 h6 t)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  exact c235 h h15 h3 h9 h5 h1 h16
theorem c13322 (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c6727 h _x17 _x6 t
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1874 h _x5 _x10 _x17 _x19 _x6 t _x18 _x20)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c1873 h _x5 _x10 _x17 _x19 _x6 t _x18 _x20)
  exact c232 h _x4 _x3 h1 h2 h3 _x13
theorem c13323 (_x12 : ¬ p false 2 3) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 1 3 := fun t => c10284 h h0 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c824 h _x9 h2 t _x21 _x14 _x13
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c982 h _x1 t _x4 _x5 _x12 _x16 _x17 h3)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c967 h _x1 _x4 _x5 t _x12 _x16 _x17 h3)
  have h10 : ¬ p false 1 5 := fun t => c442 h h9 h8 _x13 _x9 t _x21
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c535 h h5 h7 h11 t h4 h6
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h14 : ¬ p true 1 2 := fun t => c141 h h0 h5 h6 h13 t h11
  have h15 : ¬ p true 1 6 := fun t => c601 h h0 h5 h6 h4 t h11
  have h16 : ¬ p true 2 5 := fun t => c59 h h5 h7 h11 t h13 h6
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h18 : ¬ p true 4 6 := fun t => c529 h h5 h7 h11 h17 h4 t
  have h19 : ¬ p true 2 4 := fun t => c63 h h5 h7 h11 h17 h13 t
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h21 : ¬ p false 4 5 := fun t => c454 h h9 h8 _x14 t _x9 h20
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h23 : ¬ p true 0 2 := fun t => c69 h t h7 h11 h22 h6 h13
  have h24 : ¬ p true 0 6 := fun t => c531 h t h7 h11 h22 h6 h4
  exact c1599 h h23 h14 h19 h16 h24 h15 h18 h12
theorem c13324 (_x18 : p false 3 6) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 0 5 := fun t => c658 h t _x2 _x15 _x18 _x16 _x19
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c10284 h h2 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c820 h t h4 _x18 _x15 _x14 _x19
  have h6 : ¬ p false 0 4 := fun t => c654 h t _x2 _x14 _x21 _x18 _x16
  have h7 : ¬ p false 0 3 := fun t => c668 h t _x2 _x15 _x21 _x19 _x16
  have h8 : ¬ p false 0 6 := fun t => c650 h t _x2 _x14 _x19 _x16 _x18
  have h9 : ¬ p false 1 6 := fun t => c806 h t h4 _x16 _x19 _x14 _x15
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c863 h h7 h6 h1 h8 _x7 h5 t h9)
  have h11 : ¬ p false 4 6 := fun t => c808 h h10 h4 _x16 t _x15 _x14
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h14 : ¬ p false 0 1 := fun t => c284 h _x2 t h4 _x18 _x21 _x14
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p false 2 4 := fun t => c804 h h10 h4 _x16 t _x15 _x21
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c149 h h13 h15 h0 h17 h12 t
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h21 : ¬ p true 3 4 := fun t => c245 h h19 h13 t h17 h0 h20
  have h22 : ¬ p true 4 5 := fun t => c501 h h19 h2 t h17 h0 h20
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h24 : ¬ p true 2 5 := fun t => c495 h h19 h2 t h0 h23 h12
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h26 : ¬ p true 2 3 := fun t => c237 h h25 h13 t h0 h20 h12
  have h27 : ¬ p true 1 5 := fun t => c491 h h19 h2 t h0 h17 h12
  have h28 : ¬ p true 5 6 := fun t => c385 h h2 h15 h0 h17 h12 t
  exact c1687 h h3 h26 h21 h18 h27 h24 h22 h28
theorem c13325 (_x15 : p false 2 6) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 3 := fun t => c156 h _x4 _x1 t _x12 _x15 _x20
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c726 h h4 _x4 _x20 _x15 _x12 t
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h2 h1 t h5)
  have h7 : ¬ p false 0 3 := fun t => c174 h t _x1 h6 _x20 _x15 _x12
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c12028 h _x15 _x20 _x7 t h1)
  have h12 : ¬ p false 2 5 := fun t => c402 h h4 _x1 h6 _x20 _x15 t
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c691 h h11 h8 h10 h13 h9 t
  have h15 : ¬ p true 5 6 := fun t => c347 h h11 h8 h1 h2 h13 t
  have h16 : ¬ p true 0 2 := fun t => c5792 h _x12 h1 h10 t
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c462 h h4 h17 _x15 _x20 h6 t
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c351 h h11 h8 h1 h19 h13 t
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h5 t h1)
  have h22 : ¬ p false 3 4 := fun t => c170 h h21 _x1 h6 t _x12 _x15
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h24 : ¬ p true 0 1 := fun t => c61 h h8 t h19 h13 h9 h23
  have h25 : ¬ p true 1 6 := fun t => c365 h h11 h8 h10 h13 h2 t
  have h26 : ¬ p true 0 4 := fun t => c113 h t h8 h1 h19 h13 h9
  exact c1149 h h24 h16 h26 h3 h25 h20 h14 h15
theorem c13326 (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c8211 h _x11 _x6 _x4 _x9 _x1 _x19 _x2 _x15 t _x13 _x7)
  have h1 : ¬ p false 1 3 := fun t => c254 h _x6 _x4 _x13 _x7 t h0
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c146 h _x6 _x1 _x7 _x13 t h0
  have h6 : ¬ p false 2 3 := fun t => c13199 h _x13 _x9 _x15 _x6 _x4 t _x1 _x2 _x19 _x11 _x7
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c10492 h _x15 _x1 _x9 h5 _x7 h6 t _x13 _x6 h2)
  exact c496 h _x6 h4 h7 _x13 _x9 _x11
theorem c13327 (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c579 h t _x24 _x39 _x32 _x30 _x40
  have h1 : ¬ p true 0 6 := fun t => c567 h t _x24 _x37 _x40 _x31 _x32
  have h2 : ¬ p true 0 4 := fun t => c585 h t _x24 _x39 _x42 _x31 _x30
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c2306 h h0 h2 _x32 t _x34 h1 _x30 _x36 _x37 _x39 _x40 _x42)
  have h4 : ¬ p true 2 5 := fun t => c775 h _x30 h3 t _x42 _x39 _x37
  have h5 : ¬ p true 2 3 := fun t => c753 h _x30 h3 t _x39 _x42 _x40
  exact c13235 h _x32 _x36 h5 _x42 _x37 h4 _x24 _x39 _x31 _x40 _x30 _x34
theorem c13328 (_x24 : p true 0 3) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c641 h _x24 t _x34 _x40 _x42 _x39
  have h1 : ¬ p true 2 6 := fun t => c699 h _x26 _x24 _x39 t _x34 _x40
  have h2 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h6 : ¬ p true 0 4 := fun t => c705 h t _x24 _x39 _x42 _x35 _x34
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h9 : ¬ p false 1 6 := fun t => c218 h h7 h8 h5 t h3 h4
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 1 2 := fun t => c367 h _x26 _x24 _x39 h10 t _x35
  have h12 : ¬ p true 4 6 := fun t => c703 h _x26 _x24 _x39 t _x34 _x35
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c160 h h8 t h3 h4 h13 h5
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c307 h _x24 h15 h10 _x42 _x35 t
  have h17 : ¬ p true 1 4 := fun t => c579 h _x26 _x24 _x39 h10 t _x40
  exact c1505 h h0 h11 h16 h1 h6 h17 _x37 h12
theorem c13329 (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x18 : ¬ p false 3 6) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t h1)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c472 h h5 _x4 _x9 _x11 _x15 t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p true 1 6 := fun t => c359 h h2 h0 h8 h7 h3 t
  have h10 : ¬ p true 2 6 := fun t => c351 h h2 h0 h1 h3 h7 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h13 : ¬ p true 0 2 := fun t => c331 h h2 t h7 h3 h1 h12
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p true 0 1 := fun t => c287 h h2 t h3 h7 h8 h12
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c1677 h _x3 _x8 _x12 _x18 _x10 h6 _x19 t)
  have h18 : ¬ p false 2 4 := fun t => c396 h h5 h16 _x9 t _x15 h17
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c555 h h2 h0 h1 h3 h11 t
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h22 : ¬ p false 1 2 := fun t => c432 h h5 h14 t _x9 h21 h17
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c7 h h22 t)
  exact c11256 h h7 h0 h14 h15 h12 h9 h11 h23 h10 _x9 h19 h1
theorem c13330 (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c13082 h _x41 _x38 _x34 _x37 _x28 t _x39 _x42 _x29)
  exact c761 h _x29 _x28 _x34 h0 _x42 _x39
theorem c13331 (_x14 : p false 2 5) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c13083 h _x18 _x21 _x4 _x12 _x14 t _x6 _x3 _x1)
  exact c268 h _x3 _x1 h0 _x14 _x21 _x18
theorem c13332 (_x36 : p true 2 6) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x29 : p true 1 3) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c13084 h _x36 _x32 _x37 _x42 _x31 t _x29 _x40 _x34
  exact c10884 h _x34 h0 _x29
theorem c13334 (_x28 : p true 1 2) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c13086 h _x31 _x28 _x34 _x37 _x41 t _x32 _x26 _x42)
  exact c10284 h _x26 h0
theorem c13335 (_x12 : p false 2 3) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x13 : p false 2 4) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c13100 h _x13 _x15 _x21 t _x1 _x12 _x7 _x11 _x5)
  exact c298 h _x5 _x1 _x11 _x15 _x12 h0
theorem c13337 (_x36 : p true 2 6) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c13103 h _x32 _x34 _x33 _x37 _x40 t _x36 _x25 _x29)
  exact c861 h _x32 h0 _x40 _x37 _x33 _x36
theorem c13338 (_x41 : p true 4 6) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c13314 h _x26 _x32 _x31 _x34 _x37 _x41 _x42 _x28 t)
  exact c10284 h _x26 h0
theorem c13339 (_x41 : p true 4 6) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x27 : ¬ p true 0 6) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x33 : p true 2 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c13104 h t _x42 _x41 _x34 _x35 _x30 _x39 _x37 _x33 _x27)
  exact c835 h h0 _x30 _x37 _x33 _x35 _x42
theorem c13342 (_x24 : ¬ p true 0 3) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c13118 h _x31 _x37 _x26 t _x32 _x39 _x35 _x24 _x30 _x40)
  exact c843 h _x32 _x30 _x40 _x35 h0 _x39
theorem c13343 (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c13120 h t _x33 _x36 _x42 _x29 _x37 _x31 _x41 _x35 _x34
  exact c10884 h _x34 h0 _x29
theorem c13344 (_x36 : p true 2 6) (_x28 : p true 1 2) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x33 : p true 2 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c13122 h _x39 _x32 _x33 _x38 _x37 _x28 _x34 _x30 t _x36)
  exact c831 h _x32 _x30 _x34 h0 _x38 _x39
theorem c13346 (_x22 : p true 0 1) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x27 : p true 0 6) (_x33 : p true 2 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c13126 h _x24 _x38 _x28 _x27 _x36 _x40 t _x22 _x33 _x35)
  exact c263 h _x27 _x22 _x28 _x33 _x38 h0
theorem c13347 (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 6 := fun t => c13127 h _x36 t _x29 _x24 _x22 _x30 _x40 _x31 _x41 _x37
  exact c11779 h _x40 h0 _x29
theorem c13349 (_x19 : p false 4 5) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x15 : p false 2 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c13132 h _x15 _x4 _x5 _x3 _x6 _x20 _x16 t _x19 _x2)
  exact c4881 h _x4 _x3 h0 _x2
theorem c13350 (_x6 : p false 0 6) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x21 : p false 5 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13134 h _x14 _x12 _x6 t _x21 _x20 _x5 _x3 _x10 _x1)
  exact c672 h _x5 _x3 _x12 h0 _x20 _x21
theorem c13352 (_x18 : p false 3 6) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x21 : p false 5 6) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c13145 h _x4 _x12 _x21 _x15 _x13 _x18 _x20 _x3 t _x2)
  exact c644 h _x3 _x2 _x13 _x20 _x21 h0
theorem c13354 (_x31 : p true 1 5) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c13154 h _x34 _x24 _x28 _x31 _x38 t _x36 _x35 _x22 _x25)
  exact c363 h h0 _x24 _x38 _x31 _x28 _x36
theorem c13356 (_x17 : p false 3 5) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13156 h _x2 _x18 _x15 _x3 _x7 _x19 _x17 t _x6 _x5)
  exact c694 h _x6 _x3 _x17 _x19 h0 _x15
theorem c13366 (_x34 : p true 2 4) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c13197 h _x42 _x27 _x25 t _x31 _x30 _x35 _x34 _x37 _x39 _x29)
  exact c805 h _x31 _x29 _x37 _x34 h0 _x42
theorem c13367 (_x3 : p false 0 3) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x13 : p false 2 4) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c13203 h t _x3 _x10 _x13 _x14 _x15 _x5 _x1 _x2 _x21 _x11)
  exact c332 h _x3 _x2 _x14 _x10 _x11 h0
theorem c13368 (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c13204 h _x19 _x16 _x4 _x15 _x14 _x7 _x2 _x21 _x1 t _x20)
  exact c412 h _x2 _x1 h0 _x19 _x20 _x15
theorem c13369 (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x32 : p true 1 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c13207 h _x32 _x26 _x28 _x35 _x24 t _x38 _x22 _x39 _x40 _x41)
  exact c305 h h0 _x22 _x32 _x39 _x38 _x35
theorem c13375 (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c13227 h _x9 t _x1 _x2 _x7 _x18 _x17 _x16 _x12 _x6 _x5)
  exact c170 h _x6 _x1 _x9 _x16 _x12 h0
theorem c13376 (_x17 : p false 3 5) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c13228 h _x20 _x1 _x15 _x4 _x10 _x7 t _x17 _x13 _x6 _x5)
  exact c362 h _x6 h0 _x17 _x10 _x7 _x15
theorem c13382 (_x33 : p true 2 3) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c3145 h _x22 _x37 _x29 _x34 _x33 _x32 _x40 _x42 _x31 _x36 t _x35)
  exact c13343 h _x36 _x34 _x42 h0 _x37 _x35 _x31 _x33 _x29
end A5.SevenCert
