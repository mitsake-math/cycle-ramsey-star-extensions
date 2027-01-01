import A5Seven030
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c6836 (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x17 : p false 3 5) (_x30 : ¬ p true 1 4) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h11 : ¬ p false 2 4 := fun t => c762 h h7 _x7 t h9 h8 _x17
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c912 h _x3 _x4 _x5 _x6 _x12 h11 _x14 t)
  have h13 : ¬ p false 4 5 := fun t => c780 h h10 _x7 h12 h8 _x17 t
  have h14 : ¬ p false 3 4 := fun t => c786 h h10 _x7 h12 h6 _x17 t
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : ¬ p true 2 6 := fun t => c741 h h1 h2 h15 h16 h4 t
  have h18 : ¬ p true 0 1 := fun t => c6835 h t h17 h16 h15 h0 h3 h4 h5 _x42 _x31 _x39 _x41 _x30
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c1392 h h18 t _x30 _x31 h17 _x39 _x41 _x42)
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c1397 h h18 t _x30 _x31 h17 _x39 _x41 _x42)
  exact c107 h h2 h0 h19 h20 _x34 h15
theorem c6837 (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x17 : p false 3 5) (_x30 : ¬ p true 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 1 2 := fun t => c6836 h t _x3 _x6 _x5 _x4 _x12 _x14 _x34 _x42 _x31 _x39 _x41 _x17 _x30
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c914 h _x3 _x4 _x5 _x6 h3 _x12 _x14 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c916 h _x3 _x4 _x5 _x6 h3 _x12 t _x14)
  exact c832 h h0 h2 h5 h4 h1 _x17
theorem c6838 (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x9 : p false 1 4) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c919 h _x1 _x4 _x5 _x6 _x7 _x12 _x14 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c921 h _x1 _x4 _x5 _x6 _x7 _x12 t _x14)
  exact c832 h _x10 _x9 h1 h0 _x18 _x17
theorem c6839 (_x6 : ¬ p false 0 6) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x17 : p false 3 5) (_x30 : ¬ p true 1 4) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c6837 h t _x6 _x5 _x4 _x12 _x14 _x34 _x42 _x31 _x39 _x41 _x17 _x30)
  have h11 : ¬ p false 0 1 := fun t => c524 h h10 t h8 h7 h4 _x17
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c6838 h t h11 _x6 _x5 _x4 _x12 _x14 h5 h6 _x17 h8)
  have h14 : ¬ p false 2 4 := fun t => c762 h h5 h13 t h7 h6 _x17
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c917 h h11 _x4 _x5 _x6 _x12 h14 _x14 t)
  have h16 : ¬ p false 4 5 := fun t => c780 h h8 h13 h15 h6 _x17 t
  have h17 : ¬ p false 3 4 := fun t => c786 h h8 h13 h15 h4 _x17 t
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h20 : ¬ p true 1 3 := fun t => c37 h h1 h12 t h2 h3 h18
  have h21 : ¬ p true 2 6 := fun t => c741 h h9 h0 h18 h19 h2 t
  have h22 : ¬ p true 1 2 := fun t => c23 h h0 h12 t h2 h19 h18
  exact c1387 h h22 h20 _x30 _x31 h21 _x39 _x41 _x42
theorem c6842 (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 2 4 := fun t => c6839 h _x6 _x5 _x4 _x12 _x14 t _x42 _x31 _x39 _x41 _x17 _x30
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c832 h h0 h3 h5 t h1 _x17
  have h7 : ¬ p false 1 2 := fun t => c762 h h0 t h5 h2 h1 _x17
  exact c914 h _x3 _x4 _x5 _x6 h7 _x12 _x14 h6
theorem c6864 (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x19 : ¬ p false 4 5) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c1483 h t _x7 _x12 _x14 _x4 _x16 _x19 _x20)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1463 h _x7 _x12 _x14 t _x4 _x16 _x19 _x20)
  exact c342 h _x5 h0 h1 _x18 _x8 _x10
theorem c6870 (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x37 : ¬ p true 3 4) (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : p false 5 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p false 0 1 := fun t => c294 h _x3 t _x10 _x21 h0 h1
  have h3 : ¬ p false 1 2 := fun t => c354 h _x6 _x3 h1 t _x10 _x21
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h6 : ¬ p true 5 6 := fun t => c385 h _x26 h4 h5 _x34 _x41 t
  have h7 : ¬ p true 1 6 := fun t => c425 h _x23 h4 t _x41 _x40 _x35
  have h8 : ¬ p true 0 6 := fun t => c387 h t h4 h5 _x35 _x40 _x41
  exact c2555 h _x33 _x37 _x24 _x36 h7 h4 _x40 _x34 h6 h8 _x23
theorem c6874 (_x12 : p false 2 3) (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c324 h _x5 _x2 _x12 _x8 t _x21
  have h1 : ¬ p false 4 6 := fun t => c624 h _x5 _x2 _x12 _x16 t _x21
  have h2 : ¬ p false 0 1 := fun t => c276 h _x5 t _x8 _x12 _x15 _x21
  exact c1274 h h2 _x7 _x10 h0 _x4 _x13 _x19 h1
theorem c6887 (_x8 : p false 1 3) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 1 2 := fun t => c190 h _x6 _x2 t _x8 _x16 _x20
  have h1 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t _x8 _x16
  have h2 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 _x15 _x20 t _x8
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c6479 h h0 h1 _x5 t _x1 _x4 _x15 _x18 _x19 _x2 _x17)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c1323 h _x1 h0 h2 h1 _x5 _x17 _x19 t)
  exact c654 h _x4 _x2 h3 h4 _x18 _x16
theorem c6888 (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x38 : p true 3 5) (_x5 : ¬ p false 0 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x32 : p true 1 6) (_x2 : p false 0 2) (_x42 : p true 5 6) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x34 : p true 2 4) (_x16 : p false 3 4) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 0 6 := fun t => c383 h t h1 _x28 _x34 h2 _x42
  have h4 : ¬ p true 3 6 := fun t => c759 h _x32 _x28 _x34 h2 _x38 t
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h7 : ¬ p false 1 3 := fun t => c6887 h t h6 h5 _x19 _x17 _x3 _x5 _x4 _x2 _x20 _x15 _x1 _x16
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c35 h h0 h1 h8 t _x34 h2
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c6480 h _x5 t _x4 _x15 h6 _x20 _x19 _x3 h10 _x2 _x17)
  have h12 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 h11 t h6 _x16
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c6486 h t _x5 _x4 h12 _x15 h6 _x20 _x19 _x3 h10 _x2 _x17)
  have h14 : ¬ p false 1 6 := fun t => c260 h h5 _x4 _x16 h10 h13 t
  have h15 : ¬ p false 1 4 := fun t => c250 h h5 _x4 t h13 h10 h6
  exact c5733 h _x4 h15 _x15 h12 _x5 _x1 h14 h5 h11 _x19 _x16 h13
theorem c6889 (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1320 h _x1 _x8 _x9 t _x5 _x14 _x17 _x21)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c1335 h _x1 t _x8 _x9 _x5 _x14 _x17 _x21)
  exact c200 h _x3 _x2 h1 h0 _x20 _x16
theorem c6890 (_x8 : ¬ p false 1 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c6889 h t _x8 _x14 _x21 _x17 _x3 _x5 _x2 _x20 _x1 _x16)
  have h1 : ¬ p false 1 2 := fun t => c242 h _x6 _x3 _x16 h0 t _x15
  have h2 : ¬ p false 1 6 := fun t => c220 h _x3 _x2 _x15 t h0 _x16
  exact c1330 h _x1 h1 _x8 h2 _x5 _x14 _x17 _x21
theorem c6891 (_x6 : p false 0 6) (_x19 : p false 4 5) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t _x19 _x16
  have h1 : ¬ p false 2 5 := fun t => c686 h _x6 _x3 _x16 _x19 t _x15
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c6890 h t h1 _x6 h0 _x17 _x3 _x5 _x2 _x20 _x15 _x1 _x16)
  have h3 : ¬ p false 1 2 := fun t => c190 h _x6 _x2 t h2 _x16 _x20
  have h4 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t h2 _x16
  have h5 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 _x15 _x20 t h2
  exact c1325 h _x1 h3 h5 h4 _x5 h1 _x17 h0
theorem c6892 (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x38 : p true 3 5) (_x5 : ¬ p false 0 5) (_x28 : p true 1 2) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c6888 h t _x17 _x3 _x38 _x5 _x28 h0 _x32 h1 _x42 h2 h3 _x1 _x34 h5)
  have h7 : ¬ p false 0 6 := fun t => c6891 h t h6 _x17 _x3 _x5 h0 h1 h2 h3 _x1 h5
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c6727 h _x17 h7 t
  have h10 : ¬ p true 2 3 := fun t => c263 h h8 h4 _x28 t _x38 _x42
  have h11 : ¬ p true 4 5 := fun t => c383 h h8 h4 _x28 _x34 t _x42
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c1493 h _x23 h10 t _x36 _x25 _x37 h11 _x41)
  have h14 : ¬ p false 1 4 := fun t => c224 h _x3 h1 h3 h2 t h12
  have h15 : ¬ p true 1 4 := fun t => c395 h h8 h4 t _x34 h13 _x42
  exact c9 h h14 h15
theorem c6893 (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 5 6 := fun t => c666 h _x4 _x2 _x15 t _x17 _x16
  have h1 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t _x8 _x16
  exact c1324 h _x1 _x7 _x9 h1 _x5 _x14 _x19 h0
theorem c6896 (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) : False := by
  have h0 : ¬ p true 0 6 := fun t => c467 h t _x25 _x30 _x28 _x35 _x42
  have h1 : ¬ p true 1 6 := fun t => c427 h _x25 _x22 t _x42 _x35 _x34
  exact c1746 h _x24 _x33 _x37 _x38 h0 h1 _x36 _x41
theorem c6900 (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c933 h _x1 _x3 _x4 _x5 _x7 _x13 _x14 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c936 h _x1 _x3 _x4 _x5 _x7 t _x13 _x14)
  exact c836 h _x10 _x9 _x16 h1 h0 _x21
theorem c6913 (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x31 : p true 1 5) (_x25 : p true 0 4) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c1608 h _x23 _x28 _x33 _x34 _x27 t _x41 _x42)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1609 h _x23 _x28 _x33 _x34 _x27 t _x41 _x42)
  exact c581 h _x25 _x24 h0 h1 _x31 _x40
theorem c6914 (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x16 : p false 3 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p false 4 5 := fun t => c622 h h2 h1 h3 _x16 t h0
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c6913 h t h5 _x33 _x41 _x42 _x23 _x28 _x24 _x27 _x31 _x25)
  have h7 : ¬ p true 2 5 := fun t => c113 h _x25 _x24 _x29 _x31 t h6
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c1603 h _x23 _x28 _x33 h7 _x27 t _x41 _x42)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c1604 h _x23 _x28 _x33 h7 _x27 t _x41 _x42)
  exact c581 h _x25 _x24 h8 h9 _x31 h5
theorem c6915 (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x16 : p false 3 4) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c6914 h t _x41 _x42 _x23 _x28 _x24 _x27 _x29 _x31 _x25 _x16)
  have h1 : ¬ p true 2 4 := fun t => c137 h _x26 _x25 t h0 _x29 _x31
  have h2 : ¬ p true 2 5 := fun t => c133 h _x26 _x25 _x30 _x29 h0 t
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c1598 h _x23 _x28 h1 h2 _x27 t _x41 _x42)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1599 h _x23 _x28 h1 h2 _x27 t _x41 _x42)
  exact c593 h _x26 _x25 _x30 h4 h3 _x38
theorem c6917 (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x4 : ¬ p false 0 4) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c1634 h _x3 _x8 t _x17 _x4 _x9 _x19 _x20)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1624 h _x3 _x8 _x17 t _x4 _x9 _x19 _x20)
  exact c302 h _x5 _x1 _x11 h1 h0 _x14
theorem c6922 (_x29 : p true 1 3) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c819 h _x31 _x29 t _x36 _x34 _x40
  have h1 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t _x36 _x41 _x40
  exact c1605 h _x23 _x28 h1 _x35 _x27 _x32 h0 _x42
theorem c6924 (_x8 : p false 1 3) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x4 : ¬ p false 0 4) : False := by
  have h0 : ¬ p false 0 3 := fun t => c346 h _x6 t _x8 _x7 _x14 _x21
  have h1 : ¬ p false 3 5 := fun t => c310 h _x6 _x2 _x7 _x8 t _x21
  have h2 : ¬ p false 3 6 := fun t => c312 h _x5 _x2 _x7 _x8 t _x21
  have h3 : ¬ p false 2 3 := fun t => c324 h _x5 _x2 t _x8 _x11 _x21
  exact c1619 h h0 h3 h1 h2 _x4 _x9 _x19 _x20
theorem c6925 (_x28 : ¬ p true 1 2) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c1600 h _x23 _x28 t _x35 _x27 _x32 _x39 _x42)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1605 h _x23 _x28 t _x35 _x27 _x32 _x39 _x42)
  exact c67 h _x24 _x22 _x31 _x40 h0 h1
theorem c6926 (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x29 : p true 1 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x4 : ¬ p false 0 4) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c1634 h _x3 _x8 t _x17 _x4 _x9 _x19 _x20)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c1624 h _x3 _x8 _x17 t _x4 _x9 _x19 _x20)
  have h9 : ¬ p false 0 1 := fun t => c6917 h _x17 _x3 _x8 _x20 t _x9 _x19 _x5 h3 h4 _x4
  have h10 : ¬ p true 0 2 := fun t => c5792 h h7 _x29 h6 t
  have h11 : ¬ p false 1 5 := fun t => c328 h _x5 _x2 h7 h8 h4 t
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : ¬ p true 3 6 := fun t => c529 h h5 h12 h13 h6 t h1
  have h15 : ¬ p true 0 6 := fun t => c507 h t h12 _x29 h6 h2 h1
  have h16 : ¬ p true 5 6 := fun t => c509 h h5 h12 _x29 h6 t h1
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c6925 h t h16 h15 h14 h13 h12 h10 h0 h2 _x35 _x32)
  have h18 : ¬ p true 2 3 := fun t => c25 h h5 h12 h17 t h6 h2
  have h19 : ¬ p true 2 4 := fun t => c29 h h0 h12 h17 t h2 h6
  exact c1595 h h10 h18 h19 _x35 h15 _x32 h14 h16
theorem c6928 (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x33 : p true 2 3) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x19 : ¬ p false 4 5) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 0 1 := fun t => c304 h _x2 t h1 _x18 _x17 h0
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 5 6 := fun t => c553 h h8 h6 _x29 h4 h5 t
  have h10 : ¬ p true 0 2 := fun t => c83 h h8 t _x33 _x29 h4 h7
  have h11 : ¬ p true 1 2 := fun t => c115 h h8 h6 _x33 t h4 h7
  have h12 : ¬ p true 3 6 := fun t => c511 h h8 h3 _x29 t h5 h7
  have h13 : ¬ p true 2 4 := fun t => c35 h h8 h3 _x29 _x33 t h7
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c1600 h h10 h11 h13 _x35 t _x32 h12 h9)
  have h18 : ¬ p false 3 4 := fun t => c754 h h1 h15 h16 t _x17 h14
  have h19 : ¬ p true 1 5 := fun t => c555 h h17 h6 _x29 t h7 h5
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c1018 h h2 _x3 _x5 t _x9 h18 _x19 _x20)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  exact c314 h h20 _x2 h15 h21 _x17 _x18
theorem c6929 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x25 : p true 0 4) (_x20 : ¬ p false 4 6) (_x33 : p true 2 3) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x19 : ¬ p false 4 5) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : ¬ p false 0 1 := fun t => c304 h _x2 t h5 _x18 _x17 h4
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c175 h h2 h7 h0 h1 t _x33
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c6928 h t _x2 _x17 _x18 _x9 _x20 _x33 _x3 _x29 _x19 _x35 _x32)
  have h10 : ¬ p false 1 2 := fun t => c318 h h9 _x2 t h5 _x18 _x17
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c25 h _x25 h7 h11 _x33 t h3
  have h13 : ¬ p true 0 5 := fun t => c115 h t h2 _x33 h11 h0 h3
  have h14 : ¬ p true 1 5 := fun t => c117 h _x25 h2 _x33 h11 t h3
  have h15 : ¬ p true 3 6 := fun t => c145 h _x25 h7 h11 _x33 t h1
  have h16 : ¬ p true 0 6 := fun t => c235 h t h2 _x33 h11 h0 h1
  exact c1911 h h13 h14 _x35 h12 h16 _x32 h8 h15
theorem c6930 (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x23 : p true 0 2) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c77 h _x24 _x23 _x28 _x30 _x40 t
  have h1 : ¬ p true 3 6 := fun t => c197 h _x24 _x23 _x28 _x30 _x41 t
  exact c1911 h _x26 _x31 _x35 h0 _x27 _x32 _x36 h1
theorem c6931 (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x19 : ¬ p false 4 5) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c1629 h _x3 _x8 _x12 t _x4 _x9 _x19 _x20)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c1634 h _x3 _x8 _x12 t _x4 _x9 _x19 _x20)
  have h9 : ¬ p false 0 2 := fun t => c6929 h t h8 h7 _x9 h1 _x20 h3 _x3 _x29 _x19 _x35 _x32
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c225 h h4 h10 t h2 h0 _x29
  have h12 : ¬ p true 0 5 := fun t => c83 h t h10 h3 _x29 h0 h5
  have h13 : ¬ p true 0 6 := fun t => c203 h t h10 h3 _x29 h0 h2
  have h14 : ¬ p true 1 5 := fun t => c85 h h1 h10 h3 _x29 t h5
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h16 : ¬ p true 1 2 := fun t => c6930 h t h14 h13 h12 h11 h10 h0 h2 h4 h5 _x35 _x32
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h18 : ¬ p false 0 1 := fun t => c266 h h15 t h17 h6 h8 h7
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c57 h h10 h19 h0 h5 t h3
  have h21 : ¬ p true 3 6 := fun t => c177 h h10 h19 h0 h2 t h3
  exact c1911 h h12 h14 _x35 h20 h13 _x32 h11 h21
theorem c6932 (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x19 : ¬ p false 4 5) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p true 0 5 := fun t => c83 h t _x23 _x33 _x29 h1 h0
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : ¬ p true 2 6 := fun t => c225 h h6 _x23 t h7 h1 _x29
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c1911 h h2 _x31 _x35 t _x27 _x32 h8 _x39)
  have h14 : ¬ p false 1 3 := fun t => c374 h h5 h3 h10 _x7 t h12
  have h15 : ¬ p false 2 3 := fun t => c370 h h5 h3 h4 _x7 t h12
  have h16 : ¬ p true 0 1 := fun t => c57 h _x23 t h1 h0 h13 _x33
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c6931 h h14 _x9 t _x20 h15 _x3 _x29 _x19 _x35 _x32)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h19 : ¬ p false 2 4 := fun t => c478 h h5 h17 t h10 h4 h11
  have h20 : ¬ p false 3 5 := fun t => c270 h h3 h18 _x7 h9 h12 t
  exact c1632 h _x3 h14 h15 h20 _x9 h19 _x19 _x20
theorem c6933 (_x8 : ¬ p false 1 3) (_x13 : ¬ p false 2 4) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1627 h _x3 _x8 _x12 t _x9 _x13 _x19 _x20)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1632 h _x3 _x8 _x12 t _x9 _x13 _x19 _x20)
  exact c270 h _x5 _x1 _x7 _x15 h0 h1
theorem c6934 (_x13 : ¬ p false 2 4) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c6933 h t _x13 _x12 _x1 _x5 _x7 _x15 _x9 _x20 _x3 _x19)
  have h1 : ¬ p false 3 5 := fun t => c378 h _x6 _x5 t h0 _x7 _x15
  have h2 : ¬ p false 3 6 := fun t => c374 h _x6 _x5 _x14 _x7 h0 t
  exact c1617 h _x3 _x12 h1 h2 _x9 _x13 _x19 _x20
theorem c6935 (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x19 : ¬ p false 4 5) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 2 6 := fun t => c225 h h3 _x23 t h4 h2 _x29
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h10 : ¬ p true 0 5 := fun t => c83 h t _x23 _x33 _x29 h2 h7
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c6932 h t _x33 _x31 _x27 _x7 _x23 _x9 _x20 _x3 _x29 _x19 _x35 _x32)
  have h13 : ¬ p true 0 1 := fun t => c177 h _x23 t h2 h4 h12 _x33
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c5452 h h9 h11 h0 _x19 h1 h8 h6 h14 _x7 t
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c6934 h t h15 h14 h11 h1 _x7 h6 _x9 _x20 _x3 _x19 h8)
  have h17 : ¬ p false 0 4 := fun t => c478 h h1 t h16 h8 h0 h9
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c6931 h t _x9 h17 _x20 h15 _x3 _x29 _x19 _x35 _x32)
  have h19 : ¬ p false 3 5 := fun t => c378 h h1 h11 t h18 _x7 h6
  have h20 : ¬ p false 3 6 := fun t => c374 h h1 h11 h8 _x7 h18 t
  exact c1619 h _x3 h15 h19 h20 h17 _x9 _x19 _x20
theorem c6936 (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x19 : ¬ p false 4 5) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 2 6 := fun t => c225 h h2 h4 t h3 h1 _x29
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : ¬ p true 2 3 := fun t => c6935 h t _x31 _x27 _x7 h4 _x9 _x20 _x3 _x29 _x19 _x35 _x32
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p true 3 5 := fun t => c5792 h h10 _x29 t h4
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c380 h h0 t h12 h10 _x7 h7
  have h14 : ¬ p false 0 1 := fun t => c290 h h0 t h8 h12 h10 h6
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c1034 h h14 _x2 _x3 h13 _x9 t _x19 _x20)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c1033 h h14 _x2 _x3 h13 _x9 t _x19 _x20)
  exact c856 h h7 h8 h12 h16 h15 h6
theorem c6937 (_x10 : p false 1 5) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 2 := fun t => c326 h _x6 t _x12 _x17 _x10 _x11
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c1034 h _x1 h3 _x3 _x5 _x9 t _x19 _x20)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c1033 h _x1 h3 _x3 _x5 _x9 t _x19 _x20)
  have h7 : ¬ p false 5 6 := fun t => c754 h _x11 _x7 h5 h6 _x17 t
  have h8 : ¬ p false 2 6 := fun t => c856 h _x11 _x10 _x17 h6 h5 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  exact c401 h h4 h0 h1 h2 h9 h10
theorem c6974 (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 0 4 := fun t => c89 h t _x23 _x33 _x38 _x31 _x30
  have h1 : ¬ p true 0 3 := fun t => c101 h t _x23 _x35 _x31 _x30 _x37
  exact c1145 h _x22 h1 h0 _x26 _x32 _x36 _x39 _x42
theorem c6992 (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x36 : p true 2 6) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x26 : p true 0 5) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c260 h _x6 _x4 _x16 t _x7 _x11
  have h1 : ¬ p false 3 5 := fun t => c598 h _x6 _x4 _x16 t _x10 _x11
  have h2 : ¬ p true 0 3 := fun t => c665 h t _x23 _x36 _x41 _x40 _x38
  have h3 : ¬ p true 3 6 := fun t => c631 h _x26 _x23 _x33 t _x41 _x40
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h6 : ¬ p false 2 4 := fun t => c244 h _x6 h4 _x16 t _x7 _x11
  have h7 : ¬ p false 4 5 := fun t => c566 h _x6 h4 _x16 t _x10 _x11
  have h8 : ¬ p false 0 5 := fun t => c600 h t _x4 _x16 h5 _x11 _x10
  have h9 : ¬ p false 0 2 := fun t => c194 h _x6 t _x7 _x9 _x16 h5
  exact c1518 h h9 h0 h6 _x15 h8 h1 h7 _x21
theorem c6996 (_x15 : ¬ p false 2 6) (_x13 : ¬ p false 2 4) (_x2 : ¬ p false 0 2) (_x40 : p true 4 5) (_x11 : p false 1 6) (_x36 : p true 2 6) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x26 : p true 0 5) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c631 h _x26 _x23 _x33 t _x41 _x40
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p false 0 5 := fun t => c600 h t _x4 _x16 h1 _x11 _x10
  have h3 : ¬ p true 0 3 := fun t => c665 h t _x23 _x36 _x41 _x40 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : ¬ p false 4 5 := fun t => c566 h _x6 h4 _x16 t _x10 _x11
  have h6 : ¬ p false 3 5 := fun t => c598 h _x6 _x4 _x16 t _x10 _x11
  have h7 : ¬ p false 1 2 := fun t => c6992 h _x40 _x15 t _x11 _x36 _x21 _x10 _x16 _x26 _x9 _x41 _x4 _x23 _x38 _x33 _x6
  exact c1523 h _x2 h7 _x13 _x15 h2 h6 h5 _x21
theorem c7005 (_x33 : p true 2 3) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 3 := fun t => c795 h _x32 t _x33 _x35 _x40 _x41
  have h1 : ¬ p true 3 4 := fun t => c835 h _x32 _x30 t _x33 _x35 _x42
  have h2 : ¬ p true 3 6 := fun t => c843 h _x32 _x30 _x40 _x35 _x33 t
  exact c993 h _x22 _x25 _x26 _x27 h0 h1 _x38 h2
theorem c7023 (_x19 : p false 4 5) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x18 : ¬ p false 3 6) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c626 h _x6 _x2 t _x17 _x19 _x20
  have h1 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t _x20 _x19 _x14
  exact c1215 h _x7 _x9 _x10 h1 _x3 h0 _x16 _x18
theorem c7031 (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c278 h _x6 _x1 t _x17 _x14 _x15
  have h1 : ¬ p false 0 4 := fun t => c718 h _x6 t _x16 _x17 _x14 _x15
  have h2 : ¬ p false 4 5 := fun t => c686 h _x6 _x3 _x16 t _x14 _x15
  have h3 : ¬ p false 1 6 := fun t => c300 h _x3 _x1 t _x15 _x14 _x17
  exact c1264 h _x7 h0 _x10 h3 h1 _x13 h2 _x20
theorem c7038 (_x9 : p false 1 4) (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x18 : p false 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x24 : ¬ p true 0 3) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x38 : ¬ p true 3 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c530 h _x6 _x1 _x10 t _x16 _x18
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 _x9 _x16 _x18
  have h4 : ¬ p false 0 4 := fun t => c590 h _x6 t _x9 _x10 h2 _x18
  have h5 : ¬ p false 5 6 := fun t => c514 h _x6 _x1 _x9 _x16 h2 t
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h9 : ¬ p true 3 4 := fun t => c625 h h6 _x23 _x33 t _x41 h8
  have h10 : ¬ p true 1 6 := fun t => c439 h h6 _x23 _x28 t _x41 h1
  have h11 : ¬ p true 0 1 := fun t => c385 h h6 t _x28 _x34 _x41 h8
  have h12 : ¬ p true 1 5 := fun t => c437 h h7 _x23 _x28 t h8 _x41
  have h13 : ¬ p true 1 4 := fun t => c433 h h6 _x23 _x28 t _x41 h8
  exact c1243 h h11 h13 h12 h10 _x24 h9 _x38 _x39
theorem c7039 (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 4 5 := fun t => c530 h h1 _x1 _x10 t _x16 _x18
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c1484 h _x2 _x7 _x12 _x14 t _x9 h2 _x20)
  have h10 : ¬ p false 1 6 := fun t => c598 h h1 h9 _x16 h7 _x10 t
  have h11 : ¬ p false 5 6 := fun t => c534 h h9 _x1 _x10 t _x18 _x16
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : ¬ p true 0 5 := fun t => c439 h t h0 h4 h12 h6 h3
  have h15 : ¬ p true 0 1 := fun t => c425 h h0 t h12 h6 h3 _x35
  have h16 : ¬ p true 0 4 := fun t => c441 h t h0 h4 h12 h13 h3
  exact c7005 h h5 _x35 _x38 h8 h15 h14 h6 h13 h3 h12 h16 _x27
theorem c7041 (_x12 : ¬ p false 2 3) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c1577 h _x2 _x7 _x12 t _x11 _x18 _x20 _x21)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c1582 h _x2 _x7 _x12 t _x11 _x18 _x20 _x21)
  exact c60 h _x3 _x1 _x10 h0 h1 _x16
theorem c7042 (_x2 : ¬ p false 0 2) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x40 : p true 4 5) (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c514 h _x6 _x1 _x9 _x16 _x17 t
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 0 5 := fun t => c631 h t h3 _x33 h1 h2 _x40
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c616 h _x6 h5 _x17 _x16 _x9 t
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c7041 h t h6 _x2 h0 _x7 _x18 _x3 _x10 _x16 _x20 _x1)
  have h8 : ¬ p false 2 5 := fun t => c50 h h5 _x1 _x9 _x16 h7 t
  have h9 : ¬ p false 2 4 := fun t => c46 h h5 _x1 _x9 t h7 _x17
  exact c1572 h _x2 _x7 h9 h8 h6 _x18 _x20 h0
theorem c7043 (_x2 : p false 0 2) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c514 h _x6 _x1 _x9 _x16 _x17 t
  have h1 : ¬ p false 2 5 := fun t => c52 h _x2 _x1 _x9 _x16 _x17 t
  have h2 : ¬ p false 2 4 := fun t => c64 h _x2 _x1 _x10 _x17 _x16 t
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c5002 h _x18 _x20 h1 t _x3 _x2 _x1)
  have h4 : ¬ p false 2 3 := fun t => c290 h _x6 _x1 _x10 _x17 t h3
  have h5 : ¬ p false 1 6 := fun t => c340 h _x3 _x2 h3 t _x10 _x17
  exact c1562 h _x7 h4 h2 h1 h5 _x18 _x20 h0
theorem c7044 (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c1572 h _x2 _x7 t _x14 _x11 _x18 _x20 _x21)
  have h5 : ¬ p false 0 4 := fun t => c62 h t _x1 _x10 _x17 _x12 h4
  have h6 : ¬ p false 0 5 := fun t => c118 h t _x3 _x12 h4 _x9 _x10
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  exact c487 h h8 h7 h2 h3 h1 h0
theorem c7045 (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 6 := fun t => c170 h _x6 _x1 _x9 _x16 _x12 t
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p false 0 2 := fun t => c7043 h t _x9 _x7 _x18 h2 _x10 _x16 _x20 _x1 _x17 _x6
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c514 h _x6 _x1 _x9 _x16 _x17 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c7044 h t _x14 _x12 h3 h5 _x9 _x17 _x7 _x18 h2 _x10 _x20 _x1)
  have h12 : ¬ p false 0 4 := fun t => c598 h _x6 t _x16 _x17 _x10 h11
  have h13 : ¬ p false 4 5 := fun t => c574 h _x6 h2 _x17 t _x9 h11
  have h14 : ¬ p false 0 5 := fun t => c616 h _x6 t _x17 _x16 _x9 h11
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h18 : ¬ p true 3 5 := fun t => c649 h h15 h4 h10 t h8 h9
  have h19 : ¬ p true 2 3 := fun t => c633 h h15 h4 t h8 h6 h16
  have h20 : ¬ p true 0 1 := fun t => c389 h h15 t h7 h10 h6 h9
  have h21 : ¬ p true 1 5 := fun t => c437 h h15 h4 h7 t h6 h9
  have h22 : ¬ p true 3 4 := fun t => c655 h h15 h4 h10 h6 h8 t
  have h23 : ¬ p true 1 4 := fun t => c469 h h17 h15 t h7 h1 h6
  have h24 : ¬ p true 1 6 := fun t => c441 h h15 h4 h7 t h6 h16
  exact c1246 h h20 h23 h21 h24 _x24 h19 h22 h18
theorem c7046 (_x12 : p false 2 3) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : ¬ p false 0 2 := fun t => c7043 h t _x9 _x7 _x18 h0 _x10 _x16 _x20 _x1 _x17 _x6
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c7045 h t _x12 _x9 _x17 _x7 _x18 _x6 _x24 _x10 _x16 _x20 _x1)
  have h6 : ¬ p false 0 5 := fun t => c50 h t _x1 _x9 _x16 _x12 h5
  have h7 : ¬ p false 1 6 := fun t => c358 h _x6 h0 _x12 h5 _x10 t
  have h8 : ¬ p false 4 5 := fun t => c54 h h0 _x1 _x9 t h5 _x12
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  exact c439 h h9 h2 h3 h10 h4 h11
theorem c7047 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : ¬ p false 5 6 := fun t => c514 h _x6 _x1 _x9 _x16 _x17 t
  have h2 : ¬ p false 0 2 := fun t => c7043 h t _x9 _x7 _x18 h0 _x10 _x16 _x20 _x1 _x17 _x6
  have h3 : ¬ p false 2 3 := fun t => c7046 h t _x9 _x17 _x7 _x18 _x6 _x24 _x10 _x16 _x20 _x1
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c7041 h h3 t h2 h1 _x7 _x18 h0 _x10 _x16 _x20 _x1)
  have h6 : ¬ p true 4 5 := fun t => c7042 h h2 h4 _x9 t _x7 _x18 h0 _x10 _x16 _x20 _x1 _x17 _x6
  have h7 : ¬ p false 4 5 := fun t => c574 h _x6 h0 _x17 t _x9 h5
  exact c19 h h7 h6
theorem c7048 (_x2 : ¬ p false 0 2) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c1484 h _x2 _x7 _x12 t _x4 _x9 _x19 _x20)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1479 h _x2 _x7 _x12 t _x4 _x9 _x19 _x20)
  exact c300 h _x3 _x1 _x11 h1 h0 _x17
theorem c7049 (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 1 4 := fun t => c7047 h t _x17 _x7 _x18 _x6 _x24 _x10 _x16 _x20 _x1
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p false 0 4 := fun t => c598 h _x6 t _x16 _x17 _x10 _x11
  have h8 : ¬ p false 4 5 := fun t => c566 h _x6 h5 _x16 t _x10 _x11
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h11 : ¬ p true 0 6 := fun t => c251 h t h9 h2 h3 h0 h4
  have h12 : ¬ p true 0 1 := fun t => c145 h h9 t h3 h0 h4 h6
  have h13 : ¬ p true 1 5 := fun t => c751 h t h3 h0 h4 h6 h10
  have h14 : ¬ p true 5 6 := fun t => c753 h h2 h3 h0 h4 t h10
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c7048 h t h8 h7 _x11 _x12 h1 _x17 _x7 h5 _x20 _x1)
  have h16 : ¬ p false 2 6 := fun t => c340 h h5 h15 t _x11 _x10 _x17
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c5002 h _x18 _x20 t h16 h5 h15 _x1)
  have h19 : ¬ p true 3 5 := fun t => c781 h h2 h3 h17 h4 t h10
  have h20 : ¬ p false 1 3 := fun t => c334 h _x6 h15 h18 _x17 t _x11
  have h21 : p true 1 3 := Classical.byContradiction (fun t => c8 h h20 t)
  have h22 : ¬ p true 2 5 := fun t => c773 h h21 h3 t h10 h6 h4
  have h23 : ¬ p true 0 2 := fun t => c193 h h9 t h3 h21 h4 h6
  exact c1105 h h12 h23 _x24 h11 h13 h22 h19 h14
theorem c7050 (_x40 : p true 4 5) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : ¬ p true 1 5 := fun t => c751 h t _x28 _x33 _x39 _x41 _x40
  have h2 : ¬ p true 5 6 := fun t => c753 h _x30 _x28 _x33 _x39 t _x40
  have h3 : ¬ p true 3 5 := fun t => c747 h _x32 _x28 _x33 t _x40 _x41
  have h4 : ¬ p true 2 5 := fun t => c843 h _x32 _x30 _x40 t _x33 _x39
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h7 : ¬ p false 2 4 := fun t => c60 h h0 _x1 _x10 h6 t _x16
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c3815 h h1 _x39 h8 _x33 _x30 t _x32 _x41 h2 h4 _x28
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c594 h _x6 t _x16 h10 _x10 h5
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c251 h t h12 _x30 _x28 _x33 _x39
  have h14 : ¬ p true 0 1 := fun t => c145 h h12 t _x28 _x33 _x39 _x41
  have h15 : ¬ p true 0 2 := fun t => c209 h h12 t _x33 _x39 _x32 _x30
  exact c1105 h h14 h15 _x24 h13 h1 h4 h3 h2
theorem c7051 (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c3812 h _x36 _x39 _x28 _x34 _x33 _x30 _x29 _x32 _x41 t _x35)
  have h1 : ¬ p true 3 5 := fun t => c749 h _x30 _x28 _x33 t h0 _x41
  have h2 : ¬ p true 1 5 := fun t => c829 h t _x30 _x34 _x33 _x39 h0
  exact c3900 h _x23 _x27 _x22 h2 _x33 _x40 _x36 _x30 h1 _x32 _x35
theorem c7052 (_x25 : p true 0 4) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x14 : p false 2 5) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 0 6 := fun t => c251 h t _x25 _x30 _x28 _x33 _x39
  have h2 : ¬ p true 0 1 := fun t => c145 h _x25 t _x28 _x33 _x39 _x41
  have h3 : ¬ p true 0 2 := fun t => c209 h _x25 t _x33 _x39 _x32 _x30
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 1 3 := fun t => c40 h h4 _x1 t _x16 h0 _x14
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c7051 h t h6 h3 h2 h1 _x36 _x34 _x40 _x32 _x33 _x30 _x28 _x39 _x41)
  have h8 : ¬ p true 3 5 := fun t => c769 h _x30 _x28 h7 t _x39 _x41
  exact c5000 h _x33 _x24 _x30 h6 _x39 h8 _x41 h7 _x36 _x25
theorem c7053 (_x35 : p true 2 5) (_x29 : p true 1 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c769 h _x30 _x28 _x35 t _x39 _x41
  have h1 : ¬ p true 1 5 := fun t => c849 h t _x30 _x41 _x39 _x33 _x35
  have h2 : ¬ p true 5 6 := fun t => c825 h _x30 _x29 _x39 t _x35 _x34
  exact c3665 h _x22 _x40 _x39 _x30 _x33 h1 _x34 h0 _x41 _x32 _x29 h2 _x28
theorem c7054 (_x14 : p false 2 5) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : ¬ p true 4 5 := fun t => c7050 h t h4 h3 _x30 h2 h1 _x6 _x24 _x10 _x16 h0 _x1
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : ¬ p false 2 4 := fun t => c60 h h7 _x1 _x10 _x14 t _x16
  have h9 : ¬ p false 2 6 := fun t => c686 h _x6 h7 _x16 h6 _x14 t
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : ¬ p true 0 4 := fun t => c7052 h t h11 h10 _x14 h5 h4 h3 _x30 h2 h1 _x24 _x16 h0 _x1
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c4881 h h13 h7 _x1 t
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c7041 h _x12 _x11 h14 t _x7 _x18 h7 _x10 _x16 _x20 _x1)
  have h17 : ¬ p true 0 1 := fun t => c177 h h15 t _x30 h0 h1 h3
  have h18 : ¬ p false 1 3 := fun t => c502 h _x6 _x1 t _x16 h6 h16
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c8 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c7053 h t h19 h17 h10 h5 h4 h3 _x30 h2 h1 h0
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c3812 h h11 h1 h2 h10 h3 _x30 h19 h4 h0 t h20)
  have h22 : ¬ p true 3 5 := fun t => c749 h _x30 h2 h3 t h21 h0
  have h23 : ¬ p true 1 5 := fun t => c829 h t _x30 h10 h3 h1 h21
  exact c3866 h h5 h23 h2 h3 h10 _x30 h11 h19 h22 h1 h0 h20
theorem c7055 (_x23 : p true 0 2) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p false 2 5 := fun t => c7054 h t _x11 _x12 _x30 _x7 _x18 _x6 _x24 _x10 _x16 _x20 _x1
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c849 h t _x30 h1 h2 h0 h4
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 3 5 := fun t => c769 h _x30 h6 h4 t h2 h1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : ¬ p true 4 5 := fun t => c7050 h t h8 h0 _x30 h6 h2 _x6 _x24 _x10 _x16 h1 _x1
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h12 : ¬ p true 0 1 := fun t => c177 h _x23 t _x30 h1 h2 h0
  have h13 : ¬ p true 0 4 := fun t => c209 h t _x23 h0 h2 h8 _x30
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c4881 h h14 h11 _x1 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c7041 h _x12 _x11 h15 t _x7 _x18 h11 _x10 _x16 _x20 _x1)
  have h17 : ¬ p false 1 3 := fun t => c502 h _x6 _x1 t _x16 h10 h16
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h17 t)
  have h19 : ¬ p true 0 6 := fun t => c203 h t _x23 h0 h18 _x30 h1
  have h20 : ¬ p true 5 6 := fun t => c797 h _x30 h18 h0 h4 t h1
  exact c1093 h h12 _x24 h13 h19 h5 h7 h9 h20
theorem c7056 (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 4 5 := fun t => c7050 h t h5 h0 _x30 h1 h2 _x6 _x24 _x10 _x16 h4 _x1
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c7054 h t _x11 _x12 _x30 _x7 _x18 _x6 _x24 _x10 _x16 _x20 _x1
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c769 h _x30 h1 h9 t h2 h4
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c7055 h t _x11 _x12 _x30 _x7 _x18 _x6 _x24 _x10 _x16 _x20 _x1
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c64 h h13 _x1 _x10 h11 _x16 t
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c5002 h _x18 _x20 h8 t h3 h13 _x1)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c1562 h _x7 _x12 h14 h8 _x11 _x18 _x20 t)
  exact c668 h h3 h13 h15 h16 h7 _x16
theorem c7057 (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c7056 h t _x12 h0 _x7 _x18 _x6 _x24 _x10 _x16 _x20 _x1)
  have h6 : ¬ p false 4 5 := fun t => c566 h _x6 h3 _x16 t _x10 h5
  have h7 : ¬ p false 3 5 := fun t => c7049 h h5 _x12 t _x7 _x18 _x6 _x24 _x10 _x16 _x20 _x1
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : ¬ p true 2 5 := fun t => c769 h h0 h1 t h9 h2 h4
  have h11 : ¬ p true 2 6 := fun t => c781 h h0 h1 t h2 h9 h8
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : ¬ p false 2 4 := fun t => c60 h h3 _x1 _x10 h12 t _x16
  have h15 : ¬ p false 1 3 := fun t => c350 h _x6 h3 t _x10 h12 h13
  exact c1612 h h15 _x12 h7 _x18 _x9 h14 h6 _x20
theorem c7060 (_x29 : p true 1 3) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c769 h _x30 _x28 _x35 t _x39 _x41
  have h1 : ¬ p true 4 5 := fun t => c773 h _x29 _x28 _x35 t _x41 _x39
  have h2 : ¬ p true 0 4 := fun t => c193 h t _x23 _x28 _x29 _x39 _x41
  have h3 : ¬ p true 0 1 := fun t => c165 h _x23 t _x29 _x39 _x41 _x34
  have h4 : ¬ p true 0 6 := fun t => c211 h t _x23 _x34 _x30 _x29 _x39
  have h5 : ¬ p true 5 6 := fun t => c825 h _x30 _x29 _x39 t _x35 _x34
  have h6 : ¬ p true 1 5 := fun t => c823 h t _x29 _x39 _x41 _x34 _x35
  exact c3110 h h4 h3 h2 _x32 h5 h0 h6 _x34 h1 _x41 _x29
theorem c7073 (_x6 : p false 0 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c714 h _x6 _x4 _x16 _x12 _x14 t
  have h1 : ¬ p false 2 6 := fun t => c686 h _x6 _x3 _x16 _x19 _x14 t
  have h2 : ¬ p false 4 6 := fun t => c674 h _x6 _x3 _x12 _x14 _x19 t
  exact c1372 h _x1 _x7 _x9 _x10 h1 _x18 h2 h0
theorem c7074 (_x21 : ¬ p false 5 6) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c1373 h _x1 _x7 _x9 _x10 _x6 _x18 t _x21)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1375 h _x1 _x7 _x9 _x10 _x6 t _x18 _x21)
  exact c688 h _x5 _x3 _x16 h0 h1 _x14
theorem c7075 (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) : False := by
  have h0 : ¬ p false 1 2 := fun t => c108 h _x4 _x3 _x8 t _x14 _x19
  have h1 : ¬ p false 1 4 := fun t => c132 h _x5 _x4 t _x8 _x12 _x14
  have h2 : ¬ p false 0 6 := fun t => c7073 h t _x16 _x12 _x1 h1 _x10 h0 _x19 _x4 _x3 _x14 _x18
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c7074 h t h2 h1 _x5 _x10 h0 _x3 _x16 _x1 _x14 _x18)
  have h4 : ¬ p false 4 6 := fun t => c676 h _x4 _x3 _x12 _x14 h3 t
  have h5 : ¬ p false 2 6 := fun t => c680 h _x4 _x3 _x12 t h3 _x19
  exact c1376 h _x1 h0 h1 _x10 h2 h5 _x18 h4
theorem c7094 (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x24 : ¬ p true 0 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 0 1 := fun t => c4881 h h1 h0 t _x2
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p true 5 6 := fun t => c385 h _x26 h3 _x28 _x34 _x41 t
  have h5 : ¬ p true 2 5 := fun t => c423 h _x26 h3 _x32 _x41 _x34 t
  exact c1087 h _x23 _x24 _x25 _x27 h5 _x38 _x40 h4
theorem c7096 (_x35 : ¬ p true 2 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x6 : p false 0 6) (_x3 : p false 0 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t _x9 h1 h0
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p false 4 6 := fun t => c570 h _x6 _x3 h0 h1 _x9 t
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 1 2 := fun t => c76 h _x3 _x2 t _x9 h5 h0
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p false 1 6 := fun t => c574 h _x6 _x3 h0 h5 _x9 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h11 : ¬ p false 1 3 := fun t => c104 h _x3 _x2 h10 h5 _x9 t
  have h12 : ¬ p false 3 4 := fun t => c100 h _x3 _x2 h10 h1 _x9 t
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : ¬ p true 2 6 := fun t => c3905 h t _x31 h14 _x40 h13 h3 _x39 _x38 h9 _x41 _x35 h7
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c470 h _x6 t _x9 h1 h10 h16
  have h18 : ¬ p false 0 1 := fun t => c398 h _x6 t _x9 h5 h10 h16
  exact c1280 h h18 h6 h11 h8 h17 h2 h12 h4
theorem c7100 (_x25 : p true 0 4) (_x28 : p true 1 2) (_x26 : p true 0 5) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 _x32 _x28 t
  have h1 : ¬ p true 1 3 := fun t => c607 h _x26 _x25 _x41 _x32 t _x38
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  exact c104 h _x3 _x2 h2 _x19 _x9 h3
theorem c7101 (_x28 : p true 1 2) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x6 : p false 0 6) (_x3 : p false 0 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 0 4 := fun t => c7100 h t _x28 h0 _x32 _x38 _x2 _x9 _x41 _x19 _x3
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c4881 h h2 _x3 t _x2
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c271 h h0 h4 _x28 t _x39 _x38
  have h6 : ¬ p true 3 4 := fun t => c543 h h0 h4 _x32 _x41 t _x38
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : ¬ p false 1 6 := fun t => c220 h _x3 _x2 h7 t _x9 h8
  have h10 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 h7 t _x19 h8
  have h11 : ¬ p false 1 3 := fun t => c230 h _x6 _x3 t _x9 _x13 h7
  have h12 : ¬ p false 1 2 := fun t => c242 h _x6 _x3 h8 _x9 t h7
  have h13 : ¬ p false 2 5 := fun t => c686 h _x6 _x3 h8 _x19 t h7
  exact c1330 h h3 h12 h11 h9 _x5 h13 _x17 h10
theorem c7102 (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x28 : ¬ p true 1 2) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h0 t h1 h2
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 3 5 := fun t => c76 h _x3 _x2 h0 h5 h1 t
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6542 h _x32 _x5 _x22 h6 t _x29)
  have h9 : ¬ p false 5 6 := fun t => c430 h h8 _x2 h0 h5 h1 t
  have h10 : ¬ p false 3 6 := fun t => c194 h h8 _x2 h0 h5 h2 t
  have h11 : ¬ p false 2 6 := fun t => c242 h h8 _x3 h2 h5 h0 t
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h15 : ¬ p true 2 3 := fun t => c277 h h7 _x22 _x29 t h14 h12
  have h16 : ¬ p true 2 5 := fun t => c283 h h7 _x22 _x29 h13 h14 t
  have h17 : ¬ p true 0 2 := fun t => c343 h h7 t h14 h13 _x29 h4
  exact c1511 h h17 _x28 h15 h16 _x25 _x30 _x37 _x40
theorem c7103 (_x6 : p false 0 6) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c194 h _x6 _x2 _x7 _x9 _x16 t
  have h1 : ¬ p false 2 6 := fun t => c242 h _x6 _x3 _x16 _x9 _x7 t
  have h2 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 _x7 _x8 _x16 t
  have h3 : ¬ p false 1 6 := fun t => c214 h _x6 _x2 _x13 _x16 _x8 t
  exact c1882 h _x5 _x10 _x14 _x17 h3 h1 h0 h2
theorem c7104 (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c104 h _x3 _x2 t _x19 _x9 _x8
  have h1 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t _x19 _x16
  have h2 : ¬ p false 3 5 := fun t => c76 h _x3 _x2 _x7 _x9 _x19 t
  have h3 : ¬ p false 4 6 := fun t => c4726 h _x7 _x15 t h0 _x19 _x8 _x16 _x5 _x4 _x3 _x2
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c4715 h _x15 t _x9 h2 h1 _x7 h3 h0 _x16 _x5 _x2)
  exact c4717 h h4 _x13 h2 h1 _x7 h3 h0 _x8 _x16 _x5 _x4 _x3 _x2
theorem c7105 (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x4 : p false 0 4) (_x28 : ¬ p true 1 2) (_x5 : ¬ p false 0 5) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : ¬ p false 3 5 := fun t => c76 h _x3 _x2 h4 h2 h3 t
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p true 3 4 := fun t => c543 h h6 h1 _x32 _x41 t _x38
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h4 t h3 h8
  have h10 : ¬ p true 1 3 := fun t => c7102 h t h7 _x32 _x25 h1 _x28 _x5 _x2 _x30 _x40 _x3
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c104 h _x3 _x2 t h3 h2 h11
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c423 h h6 h1 _x32 _x41 t h13
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 0 6 := fun t => c7103 h t h15 h12 h11 h9 h8 h5 h4 _x5 _x2 h2 _x3
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c7104 h t h15 h11 h8 _x4 h4 _x5 _x2 h2 h3 _x3)
  have h18 : ¬ p false 4 6 := fun t => c224 h _x3 _x2 h17 t h2 h11
  have h19 : ¬ p false 3 6 := fun t => c248 h _x4 _x3 t h17 h4 h2
  exact c1960 h h19 h18 h9 h12 h5 _x5 h16 _x4 _x3 h11 h15
theorem c7133 (_x29 : p true 1 3) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : ¬ p true 1 6 := fun t => c607 h h4 h1 h2 t _x29 h3
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c306 h _x3 _x1 h7 t _x14 _x12
  have h9 : ¬ p false 3 4 := fun t => c206 h h5 _x2 _x12 t _x9 h7
  have h10 : ¬ p false 2 4 := fun t => c238 h h5 _x3 _x12 t _x9 h7
  have h11 : ¬ p false 1 5 := fun t => c358 h h5 _x3 _x12 _x14 t h7
  exact c1769 h h0 h10 h9 _x20 _x5 h11 _x17 h8
theorem c7138 (_x22 : p true 0 1) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c663 h _x26 t _x36 _x41 _x37 _x38
  have h1 : ¬ p true 1 6 := fun t => c543 h _x26 _x22 t _x41 _x37 _x38
  have h2 : ¬ p true 5 6 := fun t => c505 h _x26 _x22 _x29 _x37 _x41 t
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h5 : ¬ p false 4 5 := fun t => c454 h _x6 _x2 _x14 t _x9 h3
  have h6 : ¬ p false 0 4 := fun t => c456 h t _x2 _x14 h4 h3 _x9
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h9 : ¬ p true 1 2 := fun t => c391 h _x26 _x22 t _x36 _x41 h7
  have h10 : ¬ p true 0 6 := fun t => c507 h t _x22 _x29 _x38 h7 _x41
  have h11 : ¬ p true 3 6 := fun t => c511 h _x26 _x22 _x29 t _x41 h7
  have h12 : ¬ p true 2 3 := fun t => c727 h _x26 h8 _x41 _x36 t _x38
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c1605 h h0 h9 h12 t h10 h1 h11 h2)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c1610 h h0 h9 h12 t h10 h1 h11 h2)
  exact c39 h _x26 _x22 _x29 _x37 h14 h13
theorem c7157 (_x29 : p true 1 3) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x34 : p true 2 4) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 1 2 := fun t => c135 h h4 h1 _x34 t _x29 h3
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c148 h _x3 _x1 h6 t _x20 _x18
  have h8 : ¬ p false 2 5 := fun t => c268 h _x3 _x1 h6 t _x21 _x18
  have h9 : ¬ p false 3 4 := fun t => c200 h _x3 _x2 h6 _x11 _x20 t
  have h10 : ¬ p false 1 5 := fun t => c316 h _x3 _x2 h6 t _x21 _x18
  exact c6713 h h7 h8 _x9 h10 h2 h9 _x5 _x1 _x2 _x17 _x29
theorem c7163 (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c49 h t _x22 _x30 _x34 _x35 _x38
  have h1 : ¬ p true 0 6 := fun t => c395 h t _x22 _x30 _x34 _x35 _x42
  exact c1761 h h0 _x29 _x33 _x37 h1 _x32 _x36 _x41
theorem c7166 (_x26 : p true 0 5) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 6 := fun t => c515 h t h1 h0 _x37 h2 _x42
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : ¬ p true 0 2 := fun t => c91 h _x26 t _x34 h0 _x29 h2
  have h7 : ¬ p true 2 5 := fun t => c39 h _x26 h1 _x29 _x37 _x34 t
  have h8 : ¬ p true 2 3 := fun t => c47 h _x26 h1 h0 _x34 t h2
  have h9 : ¬ p true 3 6 := fun t => c517 h _x26 h1 h0 _x37 t _x42
  have h10 : ¬ p true 4 6 := fun t => c505 h _x26 h1 _x29 _x37 t _x42
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c1606 h h6 _x28 h8 h7 h3 t h9 h10)
  have h17 : ¬ p true 0 4 := fun t => c547 h t h1 h16 _x42 h2 _x37
  have h18 : ¬ p true 0 3 := fun t => c565 h _x26 t _x37 h0 h16 _x42
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h21 : ¬ p false 4 5 := fun t => c722 h h5 h19 t h12 h13 h14
  have h22 : ¬ p false 5 6 := fun t => c676 h h19 h20 h13 h12 t h15
  have h23 : ¬ p false 1 3 := fun t => c192 h h19 h11 h4 t h14 h15
  have h24 : ¬ p false 0 5 := fun t => c728 h t h19 h15 h14 h13 h12
  have h25 : ¬ p false 1 6 := fun t => c236 h h19 h20 h13 h4 t h15
  exact c1318 h _x1 h23 _x9 h25 h24 _x17 h21 h22
theorem c7167 (_x11 : ¬ p false 1 6) (_x20 : p false 4 6) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 0 5 := fun t => c7166 h t _x37 _x42 _x1 _x28 _x34 _x29 _x9 _x17
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 2 6 := fun t => c817 h h4 _x29 h5 _x42 t _x34
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c488 h h3 h1 _x20 h7 h0 t
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 0 6 := fun t => c515 h t h10 h4 _x37 h5 _x42
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h14 : ¬ p true 2 5 := fun t => c803 h h13 _x29 _x37 _x34 t _x42
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c939 h t _x25 h2 h11 _x28 _x33 h14 h6)
  have h17 : ¬ p false 3 6 := fun t => c728 h h3 h1 _x20 t h9 h15
  have h18 : ¬ p false 3 4 := fun t => c730 h h12 h3 h15 h9 t _x20
  have h19 : ¬ p true 4 5 := fun t => c549 h h16 h10 h13 _x42 t _x37
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1218 h _x1 _x9 h8 _x11 t h18 _x17 h17)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  exact c674 h h12 h20 h9 h15 h21 _x20
theorem c7168 (_x20 : p false 4 6) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 0 5 := fun t => c7166 h t _x37 _x42 _x1 _x28 _x34 _x29 _x9 _x17
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c7167 h t _x20 _x33 _x25 _x37 _x42 _x1 _x28 _x34 _x29 _x9 _x17)
  have h9 : ¬ p false 0 3 := fun t => c236 h h1 t h0 h5 h8 _x20
  have h10 : ¬ p false 2 5 := fun t => c486 h h3 h1 _x20 h8 h5 t
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  exact c49 h h11 h4 h6 _x34 h12 h7
theorem c7169 (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 0 5 := fun t => c7166 h t _x37 _x42 _x1 _x28 h1 _x29 _x9 _x17
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 6 := fun t => c515 h t h5 h4 _x37 h6 _x42
  have h8 : ¬ p true 2 6 := fun t => c817 h h4 _x29 h6 _x42 t h1
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h13 : ¬ p false 4 6 := fun t => c7168 h t _x33 _x25 _x37 _x42 _x1 _x28 h1 _x29 _x9 _x17
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c525 h t h5 h4 h14 _x42 h6
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c939 h h15 _x25 h2 h7 _x28 _x33 t h8)
  have h18 : ¬ p true 1 6 := fun t => c811 h t _x29 h6 h17 h1 h14
  have h19 : ¬ p true 3 6 := fun t => c825 h h4 _x29 t _x42 h17 h1
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : ¬ p false 1 5 := fun t => c360 h h3 h16 h12 h9 h20 t
  have h23 : ¬ p false 3 4 := fun t => c260 h h11 h0 t h12 h10 h20
  have h24 : ¬ p false 5 6 := fun t => c356 h h3 h16 h12 h10 h20 t
  have h25 : ¬ p false 2 5 := fun t => c366 h h3 h16 h21 h20 h10 t
  exact c1762 h _x9 _x13 h23 h13 h22 h25 _x17 h24
theorem c7170 (_x20 : ¬ p false 4 6) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 1 6 := fun t => c827 h t h0 h1 _x33 _x38 _x42
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p true 2 6 := fun t => c817 h h0 _x29 _x38 _x42 t h1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p true 0 3 := fun t => c525 h t _x22 h0 h6 _x42 _x38
  have h8 : ¬ p true 2 5 := fun t => c797 h h0 _x29 _x33 t _x42 h6
  have h9 : ¬ p true 1 5 := fun t => c793 h t _x29 _x33 h1 h6 _x42
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h13 : ¬ p false 4 5 := fun t => c484 h _x6 _x4 t h11 _x7 h3
  exact c2234 h h10 _x13 _x20 h13 _x9 h3 h12 _x5 _x7 h11 _x6 h5
theorem c7171 (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : ¬ p true 0 5 := fun t => c7166 h t _x37 _x42 _x1 _x28 h0 _x29 _x9 _x17
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 2 6 := fun t => c817 h h3 _x29 h4 _x42 t h0
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c7169 h t _x25 _x37 _x42 _x1 _x28 _x13 _x29 _x9 _x17)
  have h12 : ¬ p true 1 6 := fun t => c827 h t h3 h0 h11 h4 _x42
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c7170 h t h11 h10 h2 _x42 h7 h8 _x13 h9 _x29 _x9 h4)
  have h15 : ¬ p false 1 5 := fun t => c488 h h2 h10 h14 h6 h8 t
  have h16 : ¬ p false 2 5 := fun t => c486 h h2 h10 h14 h13 h8 t
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : ¬ p true 4 6 := fun t => c793 h h17 _x29 h11 h0 t _x42
  have h20 : ¬ p true 0 2 := fun t => c65 h t h7 h17 h4 _x37 h0
  have h21 : ¬ p true 3 6 := fun t => c829 h h17 h3 h0 h11 t _x42
  have h22 : ¬ p true 0 3 := fun t => c49 h t h7 h3 h0 h18 h4
  exact c1141 h h20 h22 _x25 h1 h12 h5 h21 h19
theorem c7172 (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x26 : ¬ p true 0 5) (_x27 : ¬ p true 0 6) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 2 5 := fun t => c43 h _x25 _x22 _x29 h2 t h1
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h6 : ¬ p true 4 6 := fun t => c509 h _x25 _x22 _x29 h2 _x42 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c486 h h5 t h7 h0 _x7 h4
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : ¬ p true 2 6 := fun t => c817 h h9 _x29 h2 _x42 t h1
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : ¬ p true 1 5 := fun t => c63 h _x25 _x22 t h2 _x33 h1
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c1905 h _x26 h12 h3 t _x27 _x32 h10 h6)
  have h15 : ¬ p true 0 2 := fun t => c57 h t _x22 h9 h14 h2 _x33
  have h16 : ¬ p true 3 6 := fun t => c513 h _x25 _x22 _x29 t _x42 h14
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : ¬ p false 4 5 := fun t => c438 h h5 h17 _x7 h0 h7 t
  have h20 : ¬ p false 0 3 := fun t => c332 h t h17 h4 h13 h0 h18
  have h21 : ¬ p false 1 3 := fun t => c330 h h11 h17 h4 h13 t h18
  have h22 : ¬ p false 2 3 := fun t => c328 h h5 h17 t h18 h0 h13
  exact c1636 h h20 h21 h22 _x17 h8 _x9 _x13 h19
theorem c7173 (_x37 : p true 3 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 6 := fun t => c515 h t h0 h3 _x37 h4 _x42
  have h6 : ¬ p true 0 5 := fun t => c7166 h t _x37 _x42 _x1 _x28 h2 _x29 _x9 _x17
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c7171 h t _x37 _x42 _x1 _x28 _x13 _x29 _x9 _x17)
  have h9 : ¬ p true 2 5 := fun t => c43 h h8 h0 _x29 h4 t h2
  have h10 : ¬ p true 4 6 := fun t => c509 h h8 h0 _x29 h4 _x42 t
  have h11 : ¬ p true 1 6 := fun t => c547 h h8 h0 t _x42 h4 _x37
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : ¬ p true 2 3 := fun t => c7172 h t h11 h8 h6 h5 _x42 h0 h1 _x13 _x29 _x9 _x17
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p true 0 2 := fun t => c5792 h h15 _x29 h4 t
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c1606 h h16 _x28 h14 h9 h5 h11 t h10)
  have h19 : ¬ p false 4 5 := fun t => c438 h h7 h17 h1 h13 h12 t
  have h20 : ¬ p true 4 5 := fun t => c513 h h8 h0 _x29 h18 _x42 t
  exact c19 h h19 h20
theorem c7174 (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 4 6 := fun t => c509 h _x25 h1 _x29 h0 _x42 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 0 6 := fun t => c587 h t _x25 h5 _x29 h0 _x42
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h10 : ¬ p true 0 2 := fun t => c5792 h h9 _x29 h0 t
  have h11 : ¬ p false 0 5 := fun t => c730 h h8 t h4 h9 _x16 h3
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : ¬ p false 1 3 := fun t => c190 h h8 h12 h7 t _x16 h3
  have h15 : ¬ p true 3 6 := fun t => c589 h h13 _x25 h5 _x29 t _x42
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c1606 h h10 _x28 _x33 _x35 h6 t h15 h2)
  have h18 : ¬ p false 4 5 := fun t => c650 h h8 h12 h4 t _x16 h16
  have h19 : ¬ p true 0 3 := fun t => c577 h _x25 t h0 _x42 h17 h5
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c200 h h20 h12 h7 t h3 _x16
  have h22 : ¬ p false 5 6 := fun t => c656 h h20 h12 h4 t h3 _x16
  exact c1318 h _x1 h14 _x9 h21 h11 _x17 h18 h22
theorem c7175 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c7173 h t _x42 _x1 _x28 _x13 _x29 _x9 _x17
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 2 5 := fun t => c43 h _x25 h2 _x29 h6 t h4
  have h8 : ¬ p true 0 6 := fun t => c587 h t _x25 h5 _x29 h6 _x42
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c7174 h t h7 _x25 h1 _x42 _x1 _x28 _x29 _x9 _x17)
  have h10 : ¬ p true 0 5 := fun t => c47 h t h2 h5 h4 h9 h6
  have h11 : ¬ p true 1 6 := fun t => c827 h t h5 h4 h9 h6 _x42
  exact c7172 h h9 h11 _x25 h10 h8 _x42 h2 h3 _x13 _x29 _x9 _x17
theorem c7176 (_x33 : p true 2 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 2 6 := fun t => c817 h h0 _x29 _x38 _x42 t h1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c258 h _x6 _x4 _x16 t _x7 h3
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 0 5 := fun t => c47 h t h5 h0 h1 _x33 _x38
  have h7 : ¬ p true 1 6 := fun t => c827 h t h0 h1 _x33 _x38 _x42
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c7170 h t _x33 _x4 h8 _x42 h5 _x7 _x13 _x6 _x29 _x9 _x38)
  have h11 : ¬ p false 2 3 := fun t => c260 h _x6 _x4 _x16 t _x7 h9
  have h12 : ¬ p false 2 5 := fun t => c486 h h8 _x4 h10 h9 _x7 t
  have h13 : ¬ p false 1 5 := fun t => c488 h h8 _x4 h10 h3 _x7 t
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c1186 h _x1 h4 _x9 h13 t h11 _x13 h12)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h17 : ¬ p false 4 5 := fun t => c438 h h8 h14 _x7 h9 h10 t
  have h18 : ¬ p true 4 6 := fun t => c797 h h0 _x29 _x33 h15 _x42 t
  have h19 : ¬ p true 3 6 := fun t => c825 h h0 _x29 t _x42 h15 h1
  have h20 : ¬ p true 4 5 := fun t => c3741 h t h7 _x29 h19 h18 h1 h0 h16 _x38 h2 _x33 h15
  exact c19 h h17 h20
theorem c7177 (_x5 : p false 0 5) (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c730 h _x6 _x5 t _x12 _x16 _x20
  have h1 : ¬ p false 4 5 := fun t => c740 h _x6 _x5 t _x16 _x12 _x15
  have h2 : ¬ p false 5 6 := fun t => c716 h _x5 _x4 _x16 _x12 _x15 t
  exact c1317 h _x1 _x8 _x9 _x11 h0 _x17 h1 h2
theorem c7178 (_x35 : p true 2 5) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h1 t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 4 6 := fun t => c811 h h0 _x29 h1 _x35 _x34 t
  have h8 : ¬ p true 0 3 := fun t => c49 h t h4 h6 _x34 _x35 h1
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h11 : ¬ p false 0 5 := fun t => c7177 h t h9 _x11 _x12 _x8 _x4 _x16 _x15 _x1 h5 _x9 _x17
  have h12 : ¬ p false 4 5 := fun t => c6891 h h5 t _x17 h10 h11 _x4 h3 h9 _x15 _x1 _x16
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c1321 h _x1 _x8 _x9 _x11 h11 t _x17 h12)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1318 h _x1 _x8 _x9 _x11 h11 _x17 h12 t)
  exact c714 h h5 _x4 _x16 _x12 h13 h14
theorem c7179 (_x5 : ¬ p false 0 5) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 5 6 := fun t => c714 h _x6 h1 h2 h0 h3 t
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : ¬ p false 1 6 := fun t => c260 h _x6 h1 h2 h0 h5 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 1 3 := fun t => c258 h _x6 h1 h2 t h5 h7
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c1318 h _x1 h8 _x9 h6 _x5 _x17 t h4)
  have h14 : ¬ p false 3 6 := fun t => c722 h _x6 h1 h13 h3 h0 t
  have h15 : ¬ p false 0 3 := fun t => c686 h _x6 t h2 h13 h3 h7
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : ¬ p true 4 6 := fun t => c523 h h12 h9 h10 t h16 h11
  have h19 : ¬ p true 4 5 := fun t => c521 h h17 h9 h10 t _x42 h16
  exact c1488 h _x28 _x33 _x35 _x36 _x25 _x37 h19 h18
theorem c7180 (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 2 6 := fun t => c817 h h4 _x29 h5 _x42 t h2
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p true 3 4 := fun t => c7173 h t _x42 _x1 _x28 _x13 _x29 _x9 _x17
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p true 0 4 := fun t => c7175 h t _x42 _x1 _x28 _x13 _x29 _x9 _x17
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c258 h h3 h11 h9 t h1 h7
  have h13 : ¬ p true 2 3 := fun t => c7176 h t h11 h9 _x42 _x1 h1 _x13 h3 _x29 _x9 h5
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c260 h h3 h11 h9 h14 h1 t
  have h16 : ¬ p true 2 5 := fun t => c7178 h t h15 h14 h12 h11 h9 h7 _x1 h2 _x29 _x9 _x17
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c7179 h t h16 h13 h10 h8 h6 _x42 _x1 _x28 h3 _x9 _x17)
  have h19 : ¬ p false 4 6 := fun t => c730 h h3 h18 h17 h14 h9 t
  have h20 : ¬ p false 4 5 := fun t => c740 h h3 h18 t h9 h14 h7
  have h21 : ¬ p false 3 6 := fun t => c720 h h18 h11 h9 t h7 h17
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h25 : ¬ p true 0 3 := fun t => c525 h t h0 h4 h22 _x42 h5
  have h26 : ¬ p true 0 6 := fun t => c507 h t h0 _x29 h5 h23 h22
  exact c3235 h h10 h26 h25 _x28 h13 h5 h24 h4 h6 h22 h16
theorem c7181 (_x16 : p false 3 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : ¬ p false 4 5 := fun t => c622 h h3 h2 _x12 _x16 t _x21
  have h5 : ¬ p false 1 6 := fun t => c260 h h3 _x4 _x16 _x12 _x7 t
  have h6 : ¬ p false 2 5 := fun t => c714 h h3 _x4 _x16 _x12 t _x21
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h10 : ¬ p true 2 6 := fun t => c815 h h8 _x29 h0 h7 _x34 t
  have h11 : ¬ p true 4 6 := fun t => c811 h h8 _x29 h0 h9 _x34 t
  have h12 : ¬ p true 0 3 := fun t => c49 h t _x22 _x30 _x34 h9 h0
  have h13 : ¬ p true 3 6 := fun t => c831 h h8 _x30 _x34 h9 h0 t
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h18 : ¬ p false 0 5 := fun t => c716 h t _x4 _x16 _x12 h14 _x21
  exact c6480 h h18 h6 _x4 h14 h17 h15 h4 h16 _x12 h2 _x17
theorem c7182 (_x11 : ¬ p false 1 6) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x16 : ¬ p false 3 4) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x4 : p false 0 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h10 : ¬ p true 0 6 := fun t => c617 h t _x26 h8 h1 h7 h9
  have h11 : ¬ p true 4 6 := fun t => c543 h _x26 h5 h9 t h1 h8
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c1603 h _x23 _x28 _x33 _x35 h10 t h11 _x42)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : ¬ p true 4 5 := fun t => c539 h _x26 h5 h9 h12 h1 t
  have h15 : ¬ p false 1 5 := fun t => c436 h _x4 h2 h6 t h4 h13
  have h16 : ¬ p false 0 3 := fun t => c676 h _x4 t h3 h0 h4 h13
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c1218 h _x1 _x9 h15 _x11 h16 _x16 _x17 t)
  exact c722 h _x6 _x4 h17 h0 h3 h18
theorem c7183 (_x41 : ¬ p true 4 6) (_x19 : ¬ p false 4 5) (_x35 : ¬ p true 2 5) (_x5 : ¬ p false 0 5) (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x4 : p false 0 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p true 0 2 := fun t => c5792 h h4 _x29 h3 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : ¬ p false 0 3 := fun t => c676 h _x4 t h4 h1 h6 h7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c6495 h _x19 _x30 _x5 h9 _x22 h4 h5 _x17 t _x29
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c1603 h h5 _x28 _x33 _x35 h10 t _x41 _x42)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c1604 h h5 _x28 _x33 _x35 h10 t _x41 _x42)
  exact c539 h h2 _x22 h12 h11 _x37 h0
theorem c7184 (_x5 : ¬ p false 0 5) (_x33 : ¬ p true 2 3) (_x4 : p false 0 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p false 3 4 := fun t => c7181 h t h4 _x4 h3 h2 h1 _x34 _x29 h0 _x17
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 0 2 := fun t => c5792 h h4 _x29 h7 t
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h12 : ¬ p true 2 5 := fun t => c39 h h11 h2 _x29 h6 _x34 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c7182 h t h12 h11 h5 h8 _x33 _x4 _x42 _x1 _x28 h10 _x9 _x17)
  have h14 : ¬ p false 4 5 := fun t => c440 h _x4 h9 h1 h13 h3 t
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c7183 h t h14 h12 _x5 h6 _x33 _x4 _x42 h2 _x28 _x29 h0 _x17)
  have h17 : ¬ p true 1 6 := fun t => c543 h h11 h2 t h16 h6 h7
  have h18 : ¬ p true 0 6 := fun t => c507 h t h2 _x29 h7 h15 h16
  have h19 : ¬ p true 3 6 := fun t => c523 h h11 h2 h0 h16 t h7
  exact c1605 h h8 _x28 _x33 h12 h18 h17 h19 _x42
theorem c7185 (_x11 : p false 1 6) (_x33 : ¬ p true 2 3) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : ¬ p true 5 6 := fun t => c7180 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c7184 h t _x33 _x4 h1 _x1 _x28 h0 _x29 _x9 _x17)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : ¬ p false 3 4 := fun t => c7181 h t h7 _x4 h6 h5 h4 h0 _x29 h3 _x17
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 0 2 := fun t => c5792 h h7 _x29 h10 t
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c356 h h2 t h7 h4 _x11 h6
  have h14 : ¬ p false 1 3 := fun t => c324 h h2 h12 h7 t _x11 h6
  have h15 : ¬ p false 4 5 := fun t => c440 h _x4 h12 h4 _x11 h6 t
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : ¬ p true 2 5 := fun t => c49 h h16 h5 h3 h0 t h10
  have h19 : ¬ p true 0 6 := fun t => c6588 h h17 h9 h2 h16 h5 h7 h11 h10 t _x29
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h21 : ¬ p false 4 6 := fun t => c486 h h2 _x4 t _x11 h4 h20
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c1622 h h13 h14 _x17 t _x9 _x13 h15 h21)
  have h24 : ¬ p true 1 6 := fun t => c545 h h16 h5 t h22 h17 h10
  have h25 : ¬ p false 1 5 := fun t => c328 h h2 h12 h7 h23 _x11 t
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c1605 h h11 _x28 _x33 h18 h19 h24 t h1)
  have h27 : p true 1 5 := Classical.byContradiction (fun t => c10 h h25 t)
  exact c533 h h16 h5 h27 h17 h22 h26
theorem c7186 (_x40 : p true 4 5) (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c811 h _x32 _x29 _x38 t _x34 _x41
  have h1 : ¬ p true 2 6 := fun t => c815 h _x32 _x29 _x38 _x40 _x34 t
  have h2 : ¬ p true 0 6 := fun t => c507 h t _x22 _x29 _x38 _x40 _x41
  have h3 : ¬ p true 0 3 := fun t => c545 h t _x22 _x32 _x41 _x40 _x38
  exact c939 h h3 _x25 _x26 h2 _x28 _x33 h0 h1
theorem c7187 (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c3235 h _x25 _x27 _x24 _x28 _x33 _x38 _x39 _x30 t _x41 _x35)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c1089 h _x23 _x24 _x25 _x27 t _x35 _x40 _x42)
  exact c857 h _x32 h1 _x38 _x37 _x34 h0
theorem c7188 (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c482 h _x6 _x4 _x19 t _x7 _x15
  have h1 : ¬ p false 0 3 := fun t => c680 h _x4 t _x12 _x15 _x21 _x19
  exact c1218 h _x1 _x9 h0 _x11 h1 _x16 _x17 _x18
theorem c7189 (_x41 : p true 4 6) (_x11 : ¬ p false 1 6) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p false 3 4 := fun t => c7181 h t h6 h5 h4 h3 h2 _x34 _x29 h1 _x17
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 0 2 := fun t => c5792 h h6 _x29 h9 t
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : ¬ p true 2 5 := fun t => c811 h h0 _x29 h9 t _x34 _x41
  have h13 : ¬ p true 0 5 := fun t => c543 h t h3 h0 _x41 h8 h9
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p true 4 5 := fun t => c7186 h t h13 _x41 h0 _x33 _x25 h3 _x28 _x34 _x29 h9
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c722 h h11 h5 h16 h14 h6 t
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p false 2 6 := fun t => c7188 h t h17 h16 _x11 h7 h6 h5 h4 _x1 h2 h11 _x9 _x17
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p true 0 6 := fun t => c159 h t h3 _x29 h8 _x34 h20
  have h22 : ¬ p true 0 3 := fun t => c181 h t h3 h0 h20 _x34 h8
  exact c7187 h h22 h21 h18 h15 h12 _x41 h0 h8 h10 _x33 _x25 _x42 _x28 _x34 h1 h9
theorem c7190 (_x19 : p false 4 5) (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c632 h _x4 _x2 _x12 t _x21 _x19
  exact c7188 h _x15 h0 _x19 _x11 _x16 _x12 _x4 _x21 _x1 _x7 _x6 _x9 _x17
theorem c7191 (_x18 : ¬ p false 3 6) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x34 : p true 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c1218 h _x1 _x9 _x10 _x11 t _x16 _x17 _x18)
  have h5 : ¬ p true 2 5 := fun t => c853 h h1 h0 t _x34 h2 h3
  have h6 : ¬ p false 2 5 := fun t => c676 h _x4 h4 _x12 t _x21 _x20
  exact c14 h h6 h5
theorem c7192 (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 5 6 := fun t => c7180 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : ¬ p true 0 2 := fun t => c5792 h h8 _x29 h7 t
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c7181 h t h8 h0 h2 h3 h4 h5 _x29 h6 _x17
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c7184 h t _x33 h0 h1 _x1 _x28 h5 _x29 _x9 _x17)
  have h14 : ¬ p false 1 6 := fun t => c7185 h t _x33 h0 _x1 _x28 _x13 _x29 _x9 _x17
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c7189 h t h14 _x33 _x25 h1 _x1 _x28 h5 _x29 _x9 _x17
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c436 h h0 h10 h4 t h2 h17
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c857 h h15 h19 h7 h12 h5 t
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c7191 h t h18 h17 h14 h11 h8 h0 h2 _x1 h5 _x9 _x17)
  have h22 : ¬ p false 2 5 := fun t => c728 h h13 h0 h17 h21 h8 t
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h24 : ¬ p true 0 3 := fun t => c49 h t h3 h6 h5 h23 h7
  have h25 : ¬ p true 3 6 := fun t => c831 h h15 h6 h5 h23 h7 t
  have h26 : ¬ p true 0 5 := fun t => c39 h t h3 _x29 h12 h5 h23
  exact c1137 h h9 h24 _x25 h26 h20 h25 h16 h1
theorem c7193 (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 _x38 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : ¬ p true 0 5 := fun t => c47 h t h4 _x30 h5 _x33 _x38
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c312 h h7 h2 _x7 t _x18 _x21
  have h9 : ¬ p false 4 5 := fun t => c632 h _x4 h2 _x12 _x18 _x21 t
  have h10 : ¬ p false 1 5 := fun t => c370 h _x6 h7 t _x7 _x12 _x18
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c1267 h _x1 h8 h10 _x11 _x13 _x16 h9 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h14 : ¬ p false 2 5 := fun t => c728 h h7 _x4 h11 _x18 _x12 t
  have h15 : ¬ p true 2 6 := fun t => c845 h h3 _x30 h12 _x38 _x33 t
  have h16 : ¬ p true 4 6 := fun t => c855 h h3 h13 _x38 _x33 h5 t
  have h17 : ¬ p true 2 5 := fun t => c3173 h _x38 h5 _x29 _x30 _x33 h0 h13 h12 h15 h16 t
  exact c14 h h14 h17
theorem c7194 (_x20 : p false 4 6) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t _x21 _x20
  exact c7191 h _x18 h0 _x20 _x11 _x16 _x12 _x4 _x21 _x1 _x34 _x9 _x17
theorem c7195 (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h5 t
  have h7 : ¬ p false 3 4 := fun t => c7181 h t _x12 _x4 _x21 h1 _x7 h2 _x29 h4 _x17
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : ¬ p false 3 6 := fun t => c7193 h t h7 _x12 _x11 _x33 _x4 _x21 _x1 _x7 _x13 h3 _x29 h4 h5
  have h10 : ¬ p false 4 6 := fun t => c7194 h t h9 h8 h7 _x12 _x11 _x4 _x21 _x1 _x7 h2 _x9 _x17
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c187 h t h1 h0 h11 h2 _x33
  have h13 : ¬ p true 1 5 := fun t => c855 h h0 t h5 _x33 h2 h11
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  exact c354 h h3 h14 _x12 _x7 h15 _x21
theorem c7196 (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 2 5 := fun t => c831 h h3 h2 h1 t h0 h4
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c7195 h t _x11 _x33 _x4 _x21 _x1 _x7 _x13 _x29 _x9 _x17
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c1217 h _x1 _x9 t _x11 h7 _x16 _x17 _x18)
  have h12 : ¬ p true 0 2 := fun t => c185 h t h8 h3 h4 h10 h1
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c436 h _x4 h13 _x7 h11 _x21 t
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c187 h t h8 h3 h15 h1 _x33
  have h17 : ¬ p true 2 6 := fun t => c4474 h _x33 _x29 h5 h4 h10 h3 h15 t h1 h2
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : ¬ p false 1 3 := fun t => c346 h h9 h18 t _x7 h6 _x21
  have h21 : ¬ p false 4 5 := fun t => c482 h h9 _x4 t h11 _x7 h19
  exact c1612 h h20 h7 _x17 _x18 _x9 _x13 h21 h14
theorem c7197 (_x41 : p true 4 6) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x12 : ¬ p false 2 3) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p true 2 5 := fun t => c831 h _x32 h2 h1 t h0 h3
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p true 0 3 := fun t => c187 h t _x22 _x32 _x41 h1 _x33
  have h7 : ¬ p true 1 5 := fun t => c855 h _x32 t h0 _x33 h1 _x41
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h10 : ¬ p false 4 6 := fun t => c656 h h8 _x2 h5 _x21 t _x16
  have h11 : ¬ p false 4 5 := fun t => c80 h h8 _x2 _x7 h9 t _x16
  exact c1612 h _x8 _x12 _x17 _x18 _x9 _x13 h11 h10
theorem c7198 (_x2 : p false 0 2) (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x12 : ¬ p false 2 3) (_x11 : ¬ p false 1 6) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 2 5 := fun t => c831 h h3 h2 h1 t h0 h4
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 0 5 := fun t => c47 h t h7 h2 h1 _x33 h0
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c138 h h9 _x4 _x16 t _x7 h6
  have h11 : ¬ p true 4 6 := fun t => c7197 h t _x2 h10 _x16 _x18 _x12 h3 _x33 _x21 h7 _x7 _x13 _x9 _x17
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t _x21 h12
  have h14 : ¬ p false 0 3 := fun t => c656 h t _x2 h6 _x21 h12 _x16
  exact c1219 h _x1 _x9 h13 _x11 h14 _x12 _x17 _x18
theorem c7199 (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c7195 h t _x11 _x33 _x4 _x21 _x1 _x7 _x13 _x29 _x9 _x17
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 0 5 := fun t => c47 h t h3 h2 h4 _x33 h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h9 : ¬ p true 2 5 := fun t => c831 h h1 h2 h4 t h5 h8
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c7196 h t _x18 _x11 _x33 _x4 _x21 _x1 _x7 _x13 _x29 _x9 _x17)
  have h12 : ¬ p false 1 3 := fun t => c138 h h7 _x4 h11 t _x7 h10
  have h13 : ¬ p false 0 2 := fun t => c7198 h t h11 _x18 h0 _x11 _x33 _x4 _x21 _x1 _x7 _x13 _x9 _x17
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c1180 h _x1 h12 _x9 _x11 h13 h0 _x13 t)
  have h16 : ¬ p true 0 3 := fun t => c213 h t h14 h4 h2 h1 h8
  have h17 : ¬ p true 4 6 := fun t => c165 h h14 h3 _x29 h8 t h4
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  exact c688 h h7 h18 h11 h19 h15 h10
theorem c7202 (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 1 3 := fun t => c374 h _x6 _x5 _x14 _x7 t _x18
  have h1 : ¬ p false 2 6 := fun t => c720 h _x5 _x4 _x16 _x18 t _x14
  exact c1180 h _x1 h0 _x9 _x11 _x2 _x12 _x13 h1
theorem c7203 (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 2 5 := fun t => c7202 h t _x2 _x16 _x18 _x12 _x11 _x5 _x4 _x1 _x7 _x13 _x6 _x9
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1171 h _x1 _x9 t _x11 _x2 _x12 _x13 h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c1181 h _x1 t _x9 _x11 _x2 _x12 _x13 h0)
  exact c594 h _x6 _x4 _x16 h2 h1 _x21
theorem c7204 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x11 : ¬ p false 1 6) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p true 0 5 := fun t => c47 h t h2 h1 h3 _x33 _x38
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c7203 h t _x16 _x18 _x12 _x11 h5 h6 h7 _x1 _x7 _x13 _x6 _x9)
  have h9 : ¬ p false 1 3 := fun t => c312 h h5 h8 _x7 t _x18 h7
  have h10 : ¬ p false 2 5 := fun t => c654 h h6 h8 t h7 _x18 _x16
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c1177 h _x1 h9 _x9 _x11 _x12 _x13 h10 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : ¬ p false 4 5 := fun t => c658 h h5 h8 h11 _x18 _x16 t
  have h14 : ¬ p true 4 6 := fun t => c811 h h0 _x29 _x38 h12 h3 t
  have h15 : ¬ p true 0 3 := fun t => c49 h t h2 h1 h3 h12 _x38
  have h16 : ¬ p true 3 6 := fun t => c831 h h0 h1 h3 h12 _x38 t
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h18 : ¬ p true 2 6 := fun t => c845 h h0 h1 h17 _x38 _x33 t
  have h19 : ¬ p true 0 2 := fun t => c57 h t h2 h1 h17 _x38 _x33
  exact c1137 h h19 h15 _x25 h4 h18 h16 h14 _x42
theorem c7205 (_x35 : p true 2 5) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c811 h _x32 _x29 _x38 _x35 _x34 t
  have h1 : ¬ p true 0 3 := fun t => c49 h t _x22 _x30 _x34 _x35 _x38
  have h2 : ¬ p true 3 6 := fun t => c831 h _x32 _x30 _x34 _x35 _x38 t
  have h3 : ¬ p true 0 2 := fun t => c53 h t _x22 _x30 _x37 _x38 _x35
  have h4 : ¬ p true 2 6 := fun t => c839 h _x32 _x30 _x37 _x38 _x35 t
  exact c1137 h h3 h1 _x25 _x26 h4 h2 h0 _x42
theorem c7206 (_x41 : ¬ p true 4 6) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x11 : ¬ p false 1 6) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 5 := fun t => c47 h t h3 h2 _x34 _x33 h4
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t h6 h7
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c1221 h _x1 _x9 h8 _x11 t _x12 _x16 _x17)
  have h11 : ¬ p true 2 6 := fun t => c857 h h1 h9 h4 h0 _x34 t
  have h12 : ¬ p false 4 5 := fun t => c652 h h10 _x2 _x14 t h7 _x18
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c859 h h1 h9 h13 _x34 _x33 t
  have h15 : ¬ p true 0 3 := fun t => c67 h t h3 h9 h13 _x34 _x33
  exact c3172 h h5 h15 _x42 h14 h4 _x34 h2 _x33 h9 h13 h11 _x41 _x29
theorem c7207 (_x2 : p false 0 2) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x11 : ¬ p false 1 6) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c7206 h t _x2 _x14 _x16 _x18 _x12 _x11 _x33 _x4 _x42 _x1 _x7 _x34 _x29 _x9 _x17)
  have h5 : ¬ p true 0 3 := fun t => c187 h t h2 h0 h4 _x34 _x33
  have h6 : ¬ p true 1 5 := fun t => c855 h h0 t h3 _x33 _x34 h4
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  exact c316 h h7 _x2 _x7 h8 h1 _x18
theorem c7208 (_x11 : ¬ p false 1 6) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 0 5 := fun t => c47 h t h1 h0 h2 _x33 h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h10 : ¬ p false 2 3 := fun t => c7195 h t _x11 _x33 h6 h7 _x1 _x7 _x13 _x29 _x9 _x17
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c7199 h t _x11 _x33 h6 h7 _x1 _x7 _x13 _x29 _x9 _x17)
  have h12 : ¬ p false 3 4 := fun t => c7204 h t h11 h10 _x11 _x33 _x25 _x42 _x1 _x7 _x13 h8 _x29 _x9 h3
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c7205 h t h13 h9 h4 _x25 _x42 h1 h2 _x29 h0 h3
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c7207 h t h15 h12 h11 h10 _x11 _x33 h6 _x42 _x1 _x7 h2 _x29 _x9 _x17
  have h17 : ¬ p false 1 3 := fun t => c374 h h8 h5 h15 _x7 t h11
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c1180 h _x1 h17 _x9 _x11 h16 h10 _x13 t)
  have h20 : ¬ p true 4 5 := fun t => c45 h h18 h1 _x29 h3 t h2
  have h21 : ¬ p true 1 5 := fun t => c65 h h18 h1 t h3 h13 h2
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  exact c482 h h8 h6 h22 h23 _x7 h19
theorem c7210 (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c2235 h t _x12 _x3 _x13 _x20 _x19 _x9 _x10 _x2 _x7 _x6)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1617 h _x3 _x12 _x17 t _x9 _x13 _x19 _x20)
  exact c330 h _x6 _x2 _x14 _x10 h0 h1
theorem c7211 (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c7210 h t _x3 _x10 _x2 _x19 _x20 _x14 _x7 _x13 _x6 _x9 _x17)
  have h1 : ¬ p false 1 3 := fun t => c376 h _x6 _x5 _x14 h0 t _x11
  have h2 : ¬ p false 3 6 := fun t => c370 h _x6 _x5 _x10 _x7 h0 t
  exact c1622 h _x3 h1 _x17 h2 _x9 _x13 _x19 _x20
theorem c7212 (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c356 h _x5 _x3 t _x7 _x11 _x21
  have h1 : ¬ p false 3 6 := fun t => c366 h _x5 _x3 t _x11 _x7 _x14
  have h2 : ¬ p false 1 3 := fun t => c346 h _x6 _x3 t _x7 _x14 _x21
  exact c1612 h h2 h0 _x17 h1 _x9 _x13 _x19 _x20
theorem c7213 (_x14 : p false 2 5) (_x11 : p false 1 6) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 5 := fun t => c47 h t _x22 h0 h1 _x33 h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c486 h h4 _x4 t _x11 _x7 _x14
  have h6 : ¬ p false 4 5 := fun t => c484 h _x6 _x4 t _x14 _x7 _x11
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c57 h t _x22 h0 h7 h2 _x33
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c7212 h t h6 h5 _x14 _x11 h4 _x21 _x7 _x13 _x6 _x9 _x17
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p false 1 5 := fun t => c7211 h h10 t h9 h6 h5 _x14 _x11 h4 _x7 _x13 _x6 _x9 _x17
  have h13 : ¬ p true 1 5 := fun t => c67 h h11 _x22 t h7 h1 _x33
  exact c10 h h12 h13
theorem c7214 (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) (_x11 : p false 1 6) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 5 := fun t => c47 h t _x22 h0 h1 _x33 h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : ¬ p false 2 5 := fun t => c7213 h t _x11 _x33 _x4 h5 _x22 _x7 _x13 h6 _x9 _x17
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c49 h t _x22 h0 h1 h8 h2
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c356 h h4 h10 t _x7 _x11 h5
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 0 2 := fun t => c57 h t _x22 h0 h12 h2 _x33
  have h14 : ¬ p true 3 4 := fun t => c4412 h h12 _x33 h0 _x29 _x31 _x42 h2 h8 h1 t
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : ¬ p false 1 3 := fun t => c596 h h4 _x4 h16 t _x11 h5
  have h18 : ¬ p false 4 6 := fun t => c200 h h10 h15 _x7 _x11 t h16
  have h19 : ¬ p false 3 6 := fun t => c198 h _x4 h15 _x7 _x11 t h16
  exact c1612 h h17 h11 _x17 h19 _x9 _x13 _x19 h18
theorem c7215 (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 0 5 := fun t => c47 h t h1 h0 h2 _x33 h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : ¬ p false 2 5 := fun t => c7213 h t _x11 _x33 _x4 h6 h1 _x7 _x13 h7 _x9 _x17
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c49 h t h1 h0 h2 h9 h3
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c356 h h5 h11 t _x7 _x11 h6
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c7214 h t h13 _x11 _x33 _x4 _x42 h1 _x7 _x13 _x29 _x9 _x17)
  have h15 : ¬ p false 1 3 := fun t => c560 h _x4 h11 t _x11 h6 h14
  have h16 : ¬ p false 0 2 := fun t => c440 h _x4 t _x7 _x11 h6 h14
  exact c1186 h _x1 h15 _x9 _x10 h16 h12 _x13 h8
theorem c7216 (_x19 : p false 4 5) (_x10 : p false 1 5) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c580 h _x4 _x3 t _x11 _x10 _x19
  have h1 : ¬ p false 3 4 := fun t => c566 h _x6 _x3 t _x19 _x10 _x11
  have h2 : ¬ p false 0 2 := fun t => c440 h _x4 t _x7 _x11 _x21 _x19
  have h3 : ¬ p false 2 6 := fun t => c482 h _x6 _x4 _x19 _x10 _x7 t
  exact c5967 h h0 _x14 _x4 _x13 h3 h2 _x19 _x21 _x11 h1 _x17
theorem c7217 (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c7180 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c7192 h t _x25 _x1 _x28 _x13 _x29 _x9 _x17)
  have h10 : ¬ p true 0 5 := fun t => c47 h t h2 h6 h4 h9 h7
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c7208 h t h9 _x25 h0 _x1 h3 _x13 _x29 _x9 _x17)
  have h13 : ¬ p false 2 5 := fun t => c7213 h t h12 h9 h8 h1 h2 h3 _x13 h5 _x9 _x17
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c49 h t h2 h6 h4 h14 h7
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c356 h h11 h16 t h3 h12 h1
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c7215 h t h12 h9 h8 h0 _x1 h3 _x13 _x29 _x9 _x17)
  have h19 : ¬ p false 4 5 := fun t => c7216 h t h18 h16 h13 h12 h8 h1 h3 _x13 h5 _x17
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h21 : ¬ p true 0 2 := fun t => c57 h t h2 h6 h20 h7 h9
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h23 : ¬ p false 4 6 := fun t => c436 h h8 h22 h3 h18 h1 t
  have h24 : ¬ p false 3 6 := fun t => c316 h h16 h22 h3 h18 h1 t
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c20 h h23 t)
  have h26 : p false 1 3 := Classical.byContradiction (fun t => c1612 h t h17 _x17 h24 _x9 _x13 h19 h23)
  have h27 : ¬ p true 2 6 := fun t => c813 h h6 _x29 h7 h14 t h25
  have h28 : ¬ p false 2 6 := fun t => c348 h h11 h16 h26 h3 t h1
  exact c15 h h28 h27
theorem c7218 (_x4 : p false 0 4) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c7217 h t _x1 _x28 _x13 _x29 _x9 _x17)
  have h4 : ¬ p true 2 5 := fun t => c43 h h3 h2 _x29 h1 t h0
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c7180 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c7185 h _x11 t _x4 _x1 _x28 _x13 _x29 _x9 _x17)
  exact c7213 h h5 _x11 h10 _x4 h7 h2 h8 _x13 h9 _x9 _x17
theorem c7219 (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c356 h _x5 _x3 t _x7 _x11 _x21
  have h1 : ¬ p false 3 6 := fun t => c366 h _x5 _x3 t _x11 _x7 _x14
  have h2 : ¬ p false 1 3 := fun t => c346 h _x6 _x3 t _x7 _x14 _x21
  exact c1616 h h2 h0 _x17 h1 _x4 _x9 _x13 _x19
theorem c7220 (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c1621 h _x3 t _x17 _x18 _x4 _x9 _x13 _x19)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1626 h _x3 t _x17 _x18 _x4 _x9 _x13 _x19)
  exact c376 h _x6 _x5 _x14 h0 h1 _x11
theorem c7221 (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x33 : p true 2 3) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 5 := fun t => c47 h t _x22 h0 h1 _x33 h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 0 2 := fun t => c57 h t _x22 h0 h5 h2 _x33
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c7219 h t _x19 h4 _x4 _x11 _x14 _x21 _x7 _x13 _x6 _x9 _x17
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c7220 h t h8 _x19 h4 _x4 _x11 _x14 _x13 _x6 _x9 _x17)
  have h10 : ¬ p false 2 3 := fun t => c328 h h4 h7 t h9 _x11 _x10
  have h11 : ¬ p false 1 3 := fun t => c374 h _x6 h4 _x14 _x7 t h9
  exact c1636 h h8 h11 h10 _x17 _x4 _x9 _x13 _x19
theorem c7222 (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 0 6 := fun t => c159 h t _x22 _x29 _x37 _x34 _x36
  have h1 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t _x36 _x34 _x37
  have h2 : ¬ p true 3 6 := fun t => c169 h _x24 _x22 _x30 _x34 _x36 t
  have h3 : ¬ p true 4 6 := fun t => c157 h _x25 _x22 _x29 _x33 _x36 t
  exact c1904 h _x26 _x31 _x35 _x40 h0 h1 h2 h3
theorem c7223 (_x41 : ¬ p true 4 6) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x19 : p false 4 5) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c43 h _x25 _x22 _x29 _x38 t _x34
  have h1 : ¬ p true 0 5 := fun t => c47 h t _x22 _x30 _x34 _x33 _x38
  have h2 : ¬ p true 1 5 := fun t => c63 h _x25 _x22 t _x38 _x33 _x34
  have h3 : ¬ p true 4 5 := fun t => c45 h _x23 _x22 _x29 _x38 t _x34
  have h4 : ¬ p true 2 6 := fun t => c7222 h t h3 _x37 _x24 h2 h1 _x33 h0 _x25 _x22 _x34 _x29 _x30
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h7 : ¬ p true 3 6 := fun t => c5578 h _x6 h6 t h5 _x41 _x37 _x19 h4 _x22 _x7 _x29 _x23 _x38
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c1903 h h1 h2 h0 h3 t h4 h7 _x41)
  exact c6782 h _x33 h7 _x24 _x34 _x25 _x22 h3 h2 _x37 _x30 h8 _x29
theorem c7224 (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x33 : p true 2 3) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 1 5 := fun t => c63 h _x25 _x22 t h1 _x33 h2
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 0 5 := fun t => c47 h t _x22 h5 h2 _x33 h1
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c43 h _x25 _x22 _x29 h1 t h2
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : ¬ p false 2 3 := fun t => c370 h h10 h7 h4 _x7 t _x18
  have h12 : ¬ p false 1 3 := fun t => c374 h h10 h7 h9 _x7 t _x18
  have h13 : ¬ p false 3 4 := fun t => c770 h _x11 _x7 h9 _x19 t _x18
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c1635 h _x3 h12 h11 _x17 _x4 _x9 _x13 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : ¬ p false 0 2 := fun t => c438 h h7 t _x7 _x11 h14 _x19
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c45 h h17 _x22 _x29 h1 t h2
  have h19 : ¬ p true 2 6 := fun t => c7222 h t h18 h15 h0 h3 h6 _x33 h8 _x25 _x22 h2 _x29 h5
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c7223 h t h17 h15 h0 _x19 _x33 _x25 _x22 _x7 h2 h10 _x29 h5 h1)
  have h21 : ¬ p true 0 6 := fun t => c155 h t _x22 _x29 _x33 h2 h20
  have h22 : ¬ p true 1 6 := fun t => c205 h _x25 h17 _x33 _x29 t h20
  have h23 : ¬ p true 3 6 := fun t => c165 h h17 _x22 _x29 t h20 h2
  exact c1906 h h6 h3 h8 h18 h21 h22 h19 h23
theorem c7225 (_x23 : p true 0 2) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x31 : ¬ p true 1 5) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c45 h _x23 _x22 _x29 _x38 t _x34
  have h1 : ¬ p true 4 6 := fun t => c165 h _x23 _x22 _x29 _x39 t _x34
  exact c1905 h _x26 _x31 _x35 h0 _x27 _x32 _x36 h1
theorem c7226 (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x33 : p true 2 3) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 1 5 := fun t => c63 h _x25 _x22 t h0 _x33 h1
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 0 5 := fun t => c47 h t _x22 h4 h1 _x33 h0
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 2 5 := fun t => c43 h _x25 _x22 _x29 h0 t h1
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : ¬ p false 3 6 := fun t => c7224 h t _x3 _x19 _x33 _x4 _x11 _x25 _x22 _x7 _x13 _x29 _x9 _x17
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c183 h _x25 _x22 t h10 _x33 h1
  have h12 : ¬ p true 2 6 := fun t => c163 h _x25 _x22 _x29 h10 t h1
  have h13 : ¬ p true 0 6 := fun t => c167 h t _x22 h4 h1 _x33 h10
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : ¬ p true 0 2 := fun t => c7225 h t h13 h12 h11 h10 h2 h5 h7 _x22 h1 _x29 h0
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c434 h h8 h16 _x7 h3 _x19 t
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c1625 h _x3 t _x17 h9 _x4 _x9 _x13 h17)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c1620 h _x3 t _x17 h9 _x4 _x9 _x13 h17)
  exact c372 h h8 h6 h3 h18 h19 h14
theorem c7227 (_x33 : p true 2 3) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 5 := fun t => c43 h _x25 _x22 _x29 h1 t h0
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 0 5 := fun t => c47 h t _x22 h5 h0 _x33 h1
  have h7 : ¬ p true 1 5 := fun t => c63 h _x25 _x22 t h1 _x33 h0
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c7221 h t h9 _x33 _x4 _x11 h3 _x21 _x22 _x7 _x13 h4 _x9 _x17)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c7226 h t h10 _x33 _x4 _x11 _x25 _x22 _x7 _x13 _x29 _x9 _x17)
  have h12 : ¬ p false 2 3 := fun t => c356 h h8 h11 t _x7 _x11 _x21
  have h13 : ¬ p false 3 6 := fun t => c366 h h8 h11 t _x11 _x7 h3
  have h14 : ¬ p false 1 3 := fun t => c346 h h4 h11 t _x7 h3 _x21
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c1615 h h14 h12 _x17 h13 _x4 _x9 _x13 t)
  have h17 : ¬ p true 1 6 := fun t => c183 h _x25 _x22 t h15 _x33 h0
  have h18 : ¬ p true 2 6 := fun t => c163 h _x25 _x22 _x29 h15 t h0
  have h19 : ¬ p true 0 6 := fun t => c167 h t _x22 h5 h0 _x33 h15
  have h20 : ¬ p false 0 2 := fun t => c438 h h8 t _x7 _x11 h16 h10
  have h21 : ¬ p true 0 2 := fun t => c7225 h t h19 h18 h17 h15 h7 h6 h2 _x22 h0 _x29 h1
  exact c2 h h20 h21
theorem c7228 (_x18 : ¬ p false 3 6) (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1626 h _x3 _x8 _x17 _x18 _x4 _x9 _x13 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1625 h _x3 _x8 _x17 _x18 _x4 _x9 _x13 t)
  exact c434 h _x6 _x2 _x7 _x10 h0 h1
theorem c7229 (_x41 : p true 4 6) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 _x38 t
  have h2 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 _x38
  have h3 : ¬ p true 3 6 := fun t => c523 h _x26 _x22 _x30 _x41 t _x38
  have h4 : ¬ p true 0 6 := fun t => c615 h t _x26 _x38 _x29 _x30 _x41
  exact c1605 h h1 _x28 _x33 _x35 h4 h2 h3 _x42
theorem c7230 (_x10 : p false 1 5) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 5 6 := fun t => c7180 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c7217 h t _x1 _x28 _x13 _x29 _x9 _x17)
  have h6 : ¬ p false 0 4 := fun t => c7218 h t _x11 _x1 _x28 _x13 _x29 _x9 _x17
  have h7 : ¬ p true 2 3 := fun t => c7227 h t h6 _x11 h5 h4 h2 h1 _x13 _x29 _x9 _x17
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 0 2 := fun t => c5792 h h8 _x29 h0 t
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h12 : ¬ p true 2 5 := fun t => c43 h h5 h2 _x29 h0 t h11
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h16 : ¬ p false 0 3 := fun t => c358 h h14 t h8 h13 _x10 _x11
  have h17 : ¬ p false 1 3 := fun t => c322 h h14 h10 h8 t _x10 h4
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c7228 h t h17 h16 _x10 h10 h6 h1 _x13 h14 _x9 _x17)
  have h20 : ¬ p false 0 5 := fun t => c370 h h14 t _x10 h1 h8 h19
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h22 : ¬ p true 4 6 := fun t => c7229 h t h21 h7 h12 h5 h3 h2 _x28 _x29 h15 h0
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h24 : ¬ p false 4 5 := fun t => c434 h h14 h10 h1 _x10 t h23
  have h25 : ¬ p false 3 4 := fun t => c744 h _x10 h1 h8 t h23 h4
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h27 : ¬ p true 0 6 := fun t => c6495 h h24 h15 h20 h18 h2 h8 h9 _x17 t _x29
  have h28 : p true 3 4 := Classical.byContradiction (fun t => c16 h h25 t)
  have h29 : p true 3 6 := Classical.byContradiction (fun t => c1603 h h9 _x28 h7 h12 h27 t h22 h3)
  have h30 : p true 1 6 := Classical.byContradiction (fun t => c1604 h h9 _x28 h7 h12 h27 t h22 h3)
  exact c539 h h21 h2 h30 h29 h28 h26
theorem c7231 (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c593 h _x26 _x25 _x30 t _x39 _x38
  have h1 : ¬ p true 0 6 := fun t => c591 h t _x25 _x30 _x31 _x38 _x39
  exact c1604 h _x23 _x28 _x33 _x35 h1 h0 _x41 _x42
theorem c7232 (_x26 : p true 0 5) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 _x38 t
  have h2 : ¬ p true 2 5 := fun t => c43 h _x25 _x22 _x29 _x38 t _x34
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : ¬ p true 4 6 := fun t => c7229 h t _x26 _x33 h2 _x25 _x42 _x22 _x28 _x29 _x30 _x38
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c7231 h t h6 _x26 _x31 h1 _x33 h2 _x25 _x42 _x28 _x30 _x38
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c1602 h h1 _x28 _x33 h2 t h8 h6 _x42)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c1603 h h1 _x28 _x33 h2 t h8 h6 _x42)
  have h12 : ¬ p true 2 6 := fun t => c481 h _x26 _x25 _x34 t h10 _x31
  have h13 : ¬ p true 4 5 := fun t => c605 h h11 _x25 t _x38 _x29 h10
  have h14 : ¬ p true 3 4 := fun t => c617 h h11 _x26 _x38 t _x30 h10
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  exact c5631 h h9 h4 h7 h3 _x4 h17 h16 h15 h5 h0
theorem c7233 (_x27 : p true 0 6) (_x39 : ¬ p true 3 6) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x11 : p false 1 6) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : ¬ p false 0 3 := fun t => c356 h _x5 t h0 h2 _x11 h1
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p true 4 6 := fun t => c571 h _x27 h4 _x38 _x31 _x30 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c1602 h _x23 _x28 _x33 _x35 t _x39 h6 _x42)
  have h9 : ¬ p false 4 5 := fun t => c438 h _x5 h5 h2 _x11 h7 t
  have h10 : ¬ p true 4 5 := fun t => c575 h _x27 h4 _x38 t _x30 h8
  exact c19 h h9 h10
theorem c7234 (_x39 : ¬ p true 3 6) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x11 : p false 1 6) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : ¬ p false 0 3 := fun t => c356 h _x5 t h0 h2 _x11 h1
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c7233 h t _x39 _x5 _x31 _x23 _x33 _x11 _x35 _x42 _x28 _x30 _x38
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c1603 h _x23 _x28 _x33 _x35 h5 _x39 t _x42)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c1605 h _x23 _x28 _x33 _x35 h5 t _x39 _x42)
  exact c573 h _x25 h4 _x38 _x31 h7 h6
theorem c7235 (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c7217 h t _x1 _x28 _x13 _x29 _x9 _x17)
  have h4 : ¬ p true 2 5 := fun t => c43 h h3 h2 _x29 h1 t h0
  have h5 : ¬ p true 5 6 := fun t => c7180 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : ¬ p false 0 4 := fun t => c7218 h t _x11 _x1 _x28 _x13 _x29 _x9 _x17
  have h10 : ¬ p true 2 3 := fun t => c7227 h t h9 _x11 h3 h6 h2 h7 _x13 _x29 _x9 _x17
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c5792 h h11 _x29 h1 t
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c7230 h t _x11 _x1 _x28 _x13 _x29 _x9 _x17
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c7232 h t h15 h10 h9 h3 h5 h2 _x28 h0 _x29 h8 h1
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c7234 h t h17 h15 h12 h10 _x11 h4 h3 h5 _x28 h8 h1)
  have h19 : ¬ p true 4 6 := fun t => c529 h h3 h2 h15 h1 h18 t
  have h20 : ¬ p true 0 6 := fun t => c591 h t h3 h8 h15 h1 h18
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c1604 h h12 _x28 h10 h4 h20 t h19 h5)
  have h23 : ¬ p false 4 5 := fun t => c438 h h17 h13 h7 _x11 h21 t
  have h24 : ¬ p true 4 5 := fun t => c541 h h3 h2 h22 h18 h1 t
  exact c19 h h23 h24
theorem c7236 (_x39 : p true 3 6) (_x26 : ¬ p true 0 5) (_x33 : ¬ p true 2 3) (_x5 : p false 0 5) (_x23 : ¬ p true 0 2) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 2 6 := fun t => c163 h _x25 h4 _x29 _x39 t _x34
  have h9 : ¬ p true 4 5 := fun t => c541 h _x25 h4 h2 _x39 h7 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c6452 h _x28 _x26 t _x25 _x42 h9 _x39 _x33 h4 _x23 _x29)
  have h13 : ¬ p false 3 4 := fun t => c622 h h6 h1 h0 t h11 h3
  have h14 : ¬ p true 4 6 := fun t => c529 h _x25 h4 h12 h7 _x39 t
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c434 h h6 h1 h5 t h11 h15
  have h17 : ¬ p false 3 6 := fun t => c630 h _x5 h1 h0 t h15 h11
  have h18 : ¬ p false 0 3 := fun t => c678 h _x5 t h0 h10 h15 h11
  exact c1218 h _x1 _x9 h16 _x11 h18 h13 _x17 h17
theorem c7238 (_x20 : p false 4 6) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c730 h _x6 _x5 _x14 _x12 t _x20
  have h1 : ¬ p false 4 5 := fun t => c630 h _x5 _x2 _x12 _x18 _x20 t
  exact c1271 h _x1 _x8 _x10 _x11 _x4 _x13 h0 h1
theorem c7239 (_x18 : p false 3 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c370 h _x6 _x5 t _x7 _x12 _x18
  have h1 : ¬ p false 1 3 := fun t => c374 h _x6 _x5 _x14 _x7 t _x18
  have h2 : ¬ p false 4 6 := fun t => c7238 h t h1 h0 _x18 _x12 _x5 _x4 _x2 _x11 _x14 _x1 _x13 _x6
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c1270 h _x1 h1 h0 _x11 _x4 _x13 t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c1269 h _x1 h1 h0 _x11 _x4 _x13 t h2)
  exact c622 h _x6 _x2 _x12 h3 h4 _x21
theorem c7240 (_x33 : ¬ p true 2 3) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x23 : ¬ p true 0 2) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p false 1 6 := fun t => c7235 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c7217 h t _x1 _x28 _x13 _x29 _x9 _x17)
  have h7 : ¬ p true 2 5 := fun t => c43 h h6 h5 _x29 h4 t h3
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c7180 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h15 : ¬ p false 3 6 := fun t => c7239 h t h14 _x5 _x4 h0 h1 h8 h10 _x1 h11 _x13 h12
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c593 h t h6 h13 h2 h16 h4
  exact c7236 h h16 h17 _x33 _x5 _x23 h1 h6 h9 _x1 _x28 h3 _x29 _x9 _x17
theorem c7241 (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x23 : ¬ p true 0 2) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p false 1 6 := fun t => c7235 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c7217 h t _x1 _x28 _x13 _x29 _x9 _x17)
  have h7 : ¬ p true 2 5 := fun t => c43 h h6 h5 _x29 h4 t h3
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c7180 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c7240 h t _x5 _x4 _x23 _x1 _x28 _x13 _x29 _x9 _x17)
  have h14 : ¬ p true 1 5 := fun t => c63 h h6 h5 t h4 h13 h3
  have h15 : ¬ p true 3 6 := fun t => c183 h h6 h5 h2 t h13 h3
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : ¬ p false 2 3 := fun t => c370 h h12 _x5 h16 h11 t h17
  have h19 : ¬ p false 1 3 := fun t => c374 h h12 _x5 h8 h11 t h17
  have h20 : ¬ p false 0 3 := fun t => c316 h t h0 h11 h16 h10 h17
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c1636 h h20 h19 h18 _x17 _x4 _x9 _x13 t)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c1635 h h20 h19 h18 _x17 _x4 _x9 _x13 t)
  exact c434 h h12 h0 h11 h16 h21 h22
theorem c7242 (_x4 : ¬ p false 0 4) (_x23 : ¬ p true 0 2) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p false 1 6 := fun t => c7235 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c7217 h t _x1 _x28 _x13 _x29 _x9 _x17)
  have h7 : ¬ p true 2 5 := fun t => c43 h h6 h5 _x29 h4 t h3
  have h8 : ¬ p true 5 6 := fun t => c7180 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : ¬ p false 0 5 := fun t => c7241 h t _x4 _x23 _x1 _x28 _x13 _x29 _x9 _x17
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c47 h h13 h5 h11 h3 t h4
  have h15 : ¬ p true 4 6 := fun t => c7229 h t h13 h14 h7 h6 h8 h5 _x28 _x29 h11 h4
  have h16 : ¬ p true 1 5 := fun t => c7232 h h13 t h14 _x4 h6 h8 h5 _x28 h3 _x29 h11 h4
  have h17 : ¬ p true 3 6 := fun t => c593 h h13 h6 h11 h2 t h4
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c1603 h _x23 _x28 h14 h7 t h17 h15 h8)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h21 : ¬ p false 4 5 := fun t => c434 h h10 h0 h9 h20 t h18
  have h22 : ¬ p true 4 5 := fun t => c605 h h19 h6 t h4 _x29 h2
  exact c19 h h21 h22
theorem c7243 (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c7184 h _x5 t _x4 _x42 _x1 _x28 _x34 _x29 _x9 _x17)
  exact c47 h h3 h0 h1 _x34 h4 h2
theorem c7244 (_x33 : p true 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 2 3 := fun t => c7195 h t _x11 _x33 _x4 h0 _x1 _x7 _x13 _x29 _x9 _x17
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c7199 h t _x11 _x33 _x4 h0 _x1 _x7 _x13 _x29 _x9 _x17)
  have h4 : ¬ p false 3 4 := fun t => c654 h _x4 _x2 _x14 h0 h3 t
  exact c7207 h _x2 _x14 h4 h3 h2 _x11 _x33 _x4 _x42 _x1 _x7 h1 _x29 _x9 _x17
theorem c7245 (_x23 : ¬ p true 0 2) (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c7235 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c7217 h t _x1 _x28 _x13 _x29 _x9 _x17)
  have h5 : ¬ p true 2 5 := fun t => c43 h h4 h3 _x29 h2 t h1
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 5 6 := fun t => c7180 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c7242 h t _x23 _x1 _x28 _x13 _x29 _x9 _x17)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c7243 h t h13 h7 _x1 _x28 h1 _x29 _x9 _x17)
  have h15 : ¬ p true 2 3 := fun t => c7244 h t h13 h12 h0 h6 h7 _x1 h9 _x13 _x29 _x9 _x17
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c7181 h t h16 h13 h8 h3 h9 h1 _x29 h11 _x17
  have h18 : ¬ p true 0 5 := fun t => c7182 h h0 h5 t h17 _x23 h15 h13 h7 _x1 _x28 h10 _x9 _x17
  have h19 : ¬ p true 3 6 := fun t => c7236 h t h18 h15 h14 _x23 h0 h4 h7 _x1 _x28 h1 _x29 _x9 _x17
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c370 h h10 h14 t h9 h16 h20
  have h22 : ¬ p false 1 3 := fun t => c374 h h10 h14 h6 h9 t h20
  have h23 : ¬ p false 4 6 := fun t => c728 h h14 h13 t h20 h16 h6
  have h24 : ¬ p false 4 5 := fun t => c632 h h13 h12 h16 h20 h8 t
  exact c1267 h _x1 h22 h21 h0 _x13 h17 h24 h23
theorem c7246 (_x1 : ¬ p false 0 1) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c7217 h t _x1 _x28 _x13 _x29 _x9 _x17)
  have h7 : ¬ p true 2 5 := fun t => c43 h h6 h5 _x29 h4 t h1
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c7235 h t _x1 _x28 _x13 _x29 _x9 _x17
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c7245 h t _x1 _x28 _x13 _x29 _x9 _x17)
  have h12 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 h11
  have h13 : ¬ p true 0 5 := fun t => c91 h t h11 h1 h3 _x29 h4
  have h14 : ¬ p true 4 5 := fun t => c45 h h11 h5 _x29 h4 t h1
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h18 : ¬ p true 1 5 := fun t => c63 h h6 h5 t h4 h15 h1
  have h19 : ¬ p true 3 6 := fun t => c183 h h6 h5 h10 t h15 h1
  have h20 : ¬ p true 0 6 := fun t => c257 h t h6 h1 h15 _x29 h10
  have h21 : ¬ p true 4 6 := fun t => c205 h h6 h11 h15 _x29 h10 t
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c1903 h h13 h18 h7 h14 h20 t h19 h21)
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h26 : ¬ p false 1 3 := fun t => c374 h h2 h16 h8 h0 t h23
  have h27 : ¬ p true 0 3 := fun t => c233 h h6 t _x29 h10 h24 h1
  have h28 : ¬ p true 3 4 := fun t => c179 h h6 h5 h10 h24 h15 t
  have h29 : ¬ p false 0 2 := fun t => c434 h h2 t h0 h22 h17 h25
  have h30 : p false 2 6 := Classical.byContradiction (fun t => c1180 h _x1 h26 _x9 h9 h29 h12 _x13 t)
  have h31 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h27)
  have h32 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h28)
  exact c686 h h2 h31 h32 h17 h8 h30
theorem c7247 (_x32 : p true 1 6) (_x18 : p false 3 6) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 0 5 := fun t => c91 h t _x23 h2 h0 _x29 h1
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : ¬ p false 1 3 := fun t => c374 h h5 h4 _x14 h6 t _x18
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h11 : ¬ p true 5 6 := fun t => c827 h _x32 h0 h2 h9 h1 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c268 h t h10 h6 _x14 h12 _x18
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c217 h h14 _x23 h2 t _x32 _x29
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 4 5 := fun t => c386 h h5 h10 h6 _x14 t h16
  have h18 : ¬ p false 0 4 := fun t => c388 h t h10 h6 _x14 h12 h16
  exact c1636 h h13 h7 h8 _x17 h18 _x9 _x13 h17
theorem c7248 (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c486 h _x5 t _x20 _x11 _x7 _x14
  have h1 : ¬ p false 4 5 := fun t => c386 h _x6 _x1 _x7 _x14 t _x20
  exact c1636 h _x3 _x8 _x12 _x17 h0 _x9 _x13 h1
theorem c7249 (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 4 6 := fun t => c7248 h t _x3 _x11 _x8 _x14 _x5 _x12 _x1 _x7 _x13 _x6 _x9 _x17
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c1635 h _x3 _x8 _x12 _x17 t _x9 _x13 h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c1632 h _x3 _x8 _x12 _x17 _x9 _x13 t h0)
  exact c484 h _x6 h1 h2 _x14 _x7 _x11
theorem c7250 (_x18 : p false 3 6) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 0 5 := fun t => c91 h t _x23 h2 h0 _x29 h1
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : ¬ p false 1 3 := fun t => c374 h h8 h4 _x14 h7 t _x18
  have h10 : ¬ p true 1 6 := fun t => c7247 h t _x18 _x14 _x23 _x28 _x13 _x29 _x9 _x17
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c366 h h4 t _x18 h11 h7 _x14
  exact c7249 h h12 h11 _x17 h9 _x14 h4 h5 h6 h7 _x13 h8 _x9
theorem c7251 (_x20 : ¬ p false 4 6) (_x8 : ¬ p false 1 3) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c1615 h _x8 _x12 _x17 _x18 t _x9 _x13 _x20)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1612 h _x8 _x12 _x17 _x18 _x9 _x13 t _x20)
  exact c484 h _x6 h0 h1 _x14 _x7 _x11
theorem c7252 (_x8 : ¬ p false 1 3) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c7251 h t _x8 _x11 _x18 _x14 _x12 _x7 _x13 _x6 _x9 _x17)
  have h1 : ¬ p false 0 4 := fun t => c486 h _x5 t h0 _x11 _x7 _x14
  have h2 : ¬ p false 4 5 := fun t => c386 h _x6 _x1 _x7 _x14 t h0
  exact c1616 h _x8 _x12 _x17 _x18 h1 _x9 _x13 h2
theorem c7253 (_x20 : p false 4 6) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : ¬ p true 0 5 := fun t => c91 h t _x23 h6 h5 _x29 h3
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c7250 h t _x14 _x23 _x28 _x13 _x29 _x9 _x17
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c7252 h t _x11 h9 _x14 h8 h4 h2 h1 _x13 h0 _x9 _x17)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : ¬ p false 0 4 := fun t => c486 h h8 t _x20 _x11 h1 _x14
  have h13 : ¬ p false 4 5 := fun t => c386 h h0 h2 h1 _x14 t _x20
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c7220 h h9 t h13 h8 h12 _x11 _x14 _x13 h0 _x9 _x17)
  have h16 : ¬ p true 2 6 := fun t => c223 h h14 _x23 t h11 _x29 h5
  have h17 : ¬ p false 2 6 := fun t => c352 h h8 h15 h10 _x11 t _x14
  exact c15 h h17 h16
theorem c7254 (_x3 : p false 0 3) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 _x8 _x7 _x14 t
  have h1 : ¬ p false 2 6 := fun t => c352 h _x5 _x3 _x8 _x11 t _x14
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c817 h _x30 _x29 _x38 h2 h3 _x34
theorem c7255 (_x11 : p false 1 6) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c7250 h t _x14 _x23 _x28 _x13 _x29 _x9 _x17
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p true 0 5 := fun t => c91 h t _x23 h3 h1 _x29 h2
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c7252 h t _x11 h0 _x14 h5 h6 h7 h8 _x13 h9 _x9 _x17)
  have h11 : ¬ p false 4 6 := fun t => c7253 h t _x11 _x14 _x23 _x28 _x13 _x29 _x9 _x17
  have h12 : ¬ p false 0 3 := fun t => c7254 h t h10 _x11 _x14 h5 h8 h3 h9 _x29 h1 h2
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c1620 h h12 h6 _x17 h0 t _x9 _x13 h11)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c1617 h h12 h6 _x17 h0 _x9 _x13 t h11)
  exact c484 h h9 h13 h14 _x14 h8 _x11
theorem c7256 (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : ¬ p false 3 6 := fun t => c7250 h t h8 _x23 _x28 _x13 _x29 _x9 _x17
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c211 h t _x23 h5 h7 _x29 h10
  have h12 : ¬ p false 1 6 := fun t => c7255 h t h8 _x23 _x28 _x13 _x29 _x9 _x17
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c827 h h13 h7 h5 h2 h0 t
  have h15 : ¬ p true 0 4 := fun t => c209 h t _x23 h2 h10 h13 h7
  have h16 : ¬ p true 0 3 := fun t => c213 h t _x23 h5 h7 h13 h10
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h20 : ¬ p false 4 6 := fun t => c388 h h18 h3 h4 h8 h17 t
  have h21 : ¬ p false 1 3 := fun t => c346 h h6 h19 t h4 h8 h17
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c1612 h h21 h1 _x17 h9 _x9 _x13 t h20)
  have h24 : ¬ p true 0 1 := fun t => c165 h _x23 t _x29 h10 h22 h5
  have h25 : ¬ p true 1 5 := fun t => c855 h h13 t h0 h2 h5 h22
  have h26 : ¬ p false 2 6 := fun t => c392 h h18 h3 h4 t h17 h23
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c1094 h h24 h16 h15 h11 h25 _x35 t h14)
  have h28 : p true 2 6 := Classical.byContradiction (fun t => c15 h h26 t)
  exact c845 h h13 h7 h27 h0 h2 h28
theorem c7257 (_x14 : p false 2 5) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c7256 h t _x23 _x28 _x13 _x29 _x9 _x17)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 3 6 := fun t => c7250 h t _x14 _x23 _x28 _x13 _x29 _x9 _x17
  have h5 : ¬ p false 1 6 := fun t => c7255 h t _x14 _x23 _x28 _x13 _x29 _x9 _x17
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c831 h h7 h2 h1 h0 h3 h6
theorem c7258 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c534 h _x4 _x1 _x10 _x21 _x18 t
  have h1 : ¬ p false 2 6 := fun t => c488 h _x5 _x4 _x20 t _x7 _x10
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c839 h _x32 _x30 h2 _x38 _x35 h3
theorem c7259 (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p true 0 4 := fun t => c103 h t _x23 _x35 _x38 _x29 h0
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p true 0 5 := fun t => c91 h t _x23 h3 h0 _x29 _x38
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : ¬ p true 5 6 := fun t => c827 h h8 h0 h3 h7 _x38 t
  have h10 : ¬ p true 4 6 := fun t => c811 h h8 _x29 _x38 _x35 h3 t
  have h11 : ¬ p true 3 6 := fun t => c831 h h8 h0 h3 _x35 _x38 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h15 : ¬ p false 1 5 := fun t => c7258 h t h14 h13 h12 h8 h2 _x35 h5 _x1 _x7 h0 _x38
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c1166 h t _x9 h15 _x11 _x2 h6 _x13 _x14)
  have h18 : ¬ p true 0 3 := fun t => c93 h t _x23 h3 h0 h16 _x38
  have h19 : ¬ p false 4 5 := fun t => c512 h h2 _x1 h17 h14 h12 t
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c3172 h h4 h18 h9 h11 _x38 h3 h0 h7 h16 h20 t h10 _x29)
  exact c845 h h8 h0 h20 _x38 h7 h21
theorem c7261 (_x36 : p true 2 6) (_x3 : p false 0 3) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c815 h _x32 _x29 _x38 t _x34 _x36
  have h1 : ¬ p true 3 4 := fun t => c857 h _x32 _x31 _x38 t _x34 _x36
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  exact c548 h _x3 _x1 _x11 _x21 h2 h3
theorem c7262 (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c7256 h t _x23 _x28 _x13 _x29 _x9 _x17)
  have h3 : ¬ p true 0 4 := fun t => c103 h t _x23 h2 h0 _x29 h1
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : ¬ p true 0 5 := fun t => c91 h t _x23 h5 h1 _x29 h0
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h12 : ¬ p true 5 6 := fun t => c827 h _x32 h1 h5 h9 h0 t
  have h13 : ¬ p true 4 6 := fun t => c811 h _x32 _x29 h0 h2 h5 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : ¬ p false 1 5 := fun t => c7258 h t _x18 h15 h14 _x32 h4 h2 h7 h10 h11 h1 h0
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c93 h t _x23 h5 h1 h17 h0
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p true 2 6 := fun t => c7261 h t h19 h17 h14 _x32 _x11 h10 h5 _x29 h0
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1142 h t h18 h3 h6 h20 _x39 h13 h12)
  have h23 : ¬ p false 4 5 := fun t => c390 h h7 h10 h11 h21 h15 t
  exact c7214 h h23 h17 _x11 h9 h4 h12 h22 h11 _x13 _x29 _x9 _x17
theorem c7263 (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x26 : ¬ p true 0 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c1145 h _x22 t _x25 _x26 _x32 _x36 _x39 _x42)
  have h4 : ¬ p false 4 5 := fun t => c392 h h1 _x1 _x7 h0 h2 t
  have h5 : ¬ p true 4 5 := fun t => c105 h h3 _x23 _x35 t _x30 _x29
  exact c19 h h4 h5
theorem c7264 (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x18 : p false 3 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c103 h t _x23 _x35 _x38 _x29 _x30
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 _x38
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 3 4 := fun t => c150 h h1 _x1 _x7 h6 _x18 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 h8 _x38 _x35
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c7263 h t h9 _x36 _x32 _x39 h0 _x35 h2 _x23 _x1 _x7 _x29 _x30)
  have h11 : ¬ p true 4 6 := fun t => c797 h _x30 _x29 h5 _x35 h10 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c1146 h h9 t h0 h2 _x32 _x36 _x39 h11)
  have h14 : ¬ p false 1 5 := fun t => c488 h h3 h1 h12 h6 _x7 t
  have h15 : ¬ p true 1 5 := fun t => c93 h h13 _x23 _x34 _x30 t _x38
  exact c10 h h14 h15
theorem c7265 (_x24 : p true 0 3) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 4 6 := fun t => c813 h _x30 _x29 h0 _x35 _x36 t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p true 5 6 := fun t => c817 h _x30 _x29 h0 t _x36 h3
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c103 h t _x23 _x35 h0 _x29 _x30
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c91 h t _x23 h3 _x30 _x29 h0
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c93 h _x24 _x23 h3 _x30 t h0
  have h11 : ¬ p true 4 5 := fun t => c105 h _x24 _x23 _x35 t _x30 _x29
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h14 : ¬ p false 3 4 := fun t => c534 h h7 _x1 h12 h5 _x18 t
  have h15 : ¬ p false 2 6 := fun t => c488 h h9 h7 h2 t _x7 h12
  have h16 : ¬ p false 1 3 := fun t => c608 h h9 h7 h2 _x18 t h12
  have h17 : ¬ p false 0 3 := fun t => c580 h h7 t _x18 _x11 h12 h13
  exact c1421 h _x2 _x13 _x14 h15 h17 h16 h14 _x17
theorem c7266 (_x39 : ¬ p true 3 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c7256 h t _x23 _x28 _x13 _x29 _x9 _x17)
  have h4 : ¬ p false 2 5 := fun t => c7257 h t _x23 _x28 _x13 _x29 _x9 _x17
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c7259 h t _x2 h4 h3 _x23 h2 h1 _x13 _x29 _x9 h0)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 0 4 := fun t => c103 h t _x23 h3 h0 _x29 h6
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : ¬ p true 0 5 := fun t => c91 h t _x23 h8 h6 _x29 h0
  have h10 : ¬ p true 1 6 := fun t => c7262 h t _x39 _x18 h5 _x23 _x28 _x13 _x29 _x9 _x17
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c7264 h t h10 _x39 _x18 h3 _x23 h2 h1 h8 _x29 h6 h0)
  have h12 : ¬ p true 5 6 := fun t => c817 h h6 _x29 h0 t h11 h8
  have h13 : ¬ p true 4 6 := fun t => c813 h h6 _x29 h0 h3 h11 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : ¬ p true 0 3 := fun t => c7265 h t h11 _x18 h5 _x2 h4 h3 _x23 h2 h1 _x13 _x29 h6 _x17
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1143 h t h15 h7 h9 h10 _x39 h13 h12)
  have h18 : ¬ p true 4 5 := fun t => c45 h _x23 h17 _x29 h0 t h8
  have h19 : ¬ p true 3 4 := fun t => c53 h _x23 h17 h6 t h0 h3
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  exact c548 h h16 h2 h5 h14 h20 h21
theorem c7267 (_x36 : p true 2 6) (_x39 : p true 3 6) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 4 := fun t => c103 h t _x23 _x35 h0 _x29 _x30
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p true 4 5 := fun t => c821 h _x30 _x29 _x39 _x36 _x35 t
  have h5 : ¬ p true 1 5 := fun t => c833 h t _x30 h3 _x36 _x39 h0
  have h6 : ¬ p true 0 3 := fun t => c7265 h t _x36 _x18 _x11 _x2 _x14 _x35 _x23 _x1 _x7 _x13 _x29 _x30 _x17
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  exact c580 h h2 h9 _x18 _x11 h8 h7
theorem c7268 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c7256 h t _x23 _x28 _x13 _x29 _x9 _x17)
  have h4 : ¬ p false 2 5 := fun t => c7257 h t _x23 _x28 _x13 _x29 _x9 _x17
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c7259 h t _x2 h4 h3 _x23 h2 h1 _x13 _x29 _x9 h0)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 0 4 := fun t => c103 h t _x23 h3 h0 _x29 h6
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : ¬ p true 0 5 := fun t => c91 h t _x23 h9 h6 _x29 h0
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c7266 h t _x18 _x2 _x23 _x28 _x13 _x29 _x9 _x17)
  have h15 : ¬ p true 5 6 := fun t => c825 h h6 _x29 h14 t h3 h9
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p true 2 6 := fun t => c7267 h t h14 _x18 h5 _x2 h4 h3 _x23 h2 h1 _x13 _x29 h6 _x17
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c150 h h8 h2 h1 h18 _x18 t
  have h20 : ¬ p false 4 5 := fun t => c392 h h8 h2 h1 h18 h16 t
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h23 : ¬ p true 0 3 := fun t => c105 h t _x23 h3 h22 h6 _x29
  have h24 : ¬ p true 1 5 := fun t => c4412 h h22 h13 h6 _x29 t h15 h0 h3 h9 h21
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h24)
  exact c368 h h11 h25 _x18 h18 h1 h26
theorem c7269 (_x36 : ¬ p true 2 6) (_x18 : ¬ p false 3 6) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c7256 h t _x23 _x28 _x13 _x29 _x9 _x17)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p true 5 6 := fun t => c825 h h0 _x29 h3 t h2 h1
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 1 6 := fun t => c831 h t h0 h1 h2 h6 h3
  have h8 : ¬ p true 0 4 := fun t => c103 h t _x23 h2 h6 _x29 h0
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p true 0 5 := fun t => c91 h t _x23 h1 h0 _x29 h6
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 _x23
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h17 : ¬ p false 4 5 := fun t => c392 h h9 h14 h15 h16 h5 t
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c57 h _x23 t h0 h18 h6 h13
  have h20 : ¬ p true 0 3 := fun t => c105 h t _x23 h2 h18 h0 _x29
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c1144 h h19 h20 h8 h10 h7 _x36 t h4)
  have h23 : ¬ p false 1 3 := fun t => c348 h h11 h21 t h15 h16 h5
  have h24 : ¬ p true 1 5 := fun t => c823 h t _x29 h3 h22 h1 h2
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c1612 h h23 h12 _x17 _x18 _x9 _x13 h17 t)
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h24)
  exact c488 h h11 h9 h25 h16 h15 h26
theorem c7270 (_x2 : ¬ p false 0 2) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c7257 h t _x23 _x28 _x13 _x29 _x9 _x17
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c7256 h t _x23 _x28 _x13 _x29 _x9 _x17)
  have h4 : ¬ p true 0 4 := fun t => c103 h t _x23 h3 h1 _x29 h2
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : ¬ p true 0 5 := fun t => c91 h t _x23 h6 h2 _x29 h1
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c7259 h t _x2 h0 h3 _x23 h9 h10 _x13 _x29 _x9 h1)
  have h13 : ¬ p false 3 6 := fun t => c7268 h t _x2 _x23 _x28 _x13 _x29 _x9 _x17
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c825 h h2 _x29 h14 t h3 h6
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c7269 h t h13 _x23 _x28 _x13 _x29 _x9 _x17)
  have h18 : ¬ p true 4 5 := fun t => c821 h h2 _x29 h14 h17 h3 t
  have h19 : ¬ p true 1 5 := fun t => c833 h t h2 h6 h17 h14 h1
  have h20 : ¬ p true 4 6 := fun t => c813 h h2 _x29 h1 h3 h17 t
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h24 : ¬ p false 2 6 := fun t => c390 h h8 h9 h10 t h23 h21
  have h25 : ¬ p false 0 3 := fun t => c7216 h h21 h22 t h0 h12 h5 h16 h10 _x13 h11 _x17
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c5967 h h13 h0 h5 _x13 h24 _x2 h21 h16 h12 t _x17)
  have h27 : p false 1 3 := Classical.byContradiction (fun t => c1419 h _x2 _x13 h0 h24 h25 t _x17 h13)
  exact c502 h h11 h9 h27 h26 h21 h16
theorem c7271 (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c7256 h t _x23 _x28 _x13 _x29 _x9 _x17)
  have h7 : ¬ p true 0 4 := fun t => c103 h t _x23 h6 h5 _x29 h4
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c7270 h t _x23 _x28 _x13 _x29 _x9 _x17)
  have h10 : ¬ p false 0 3 := fun t => c4853 h h2 h8 t h9 h0
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c93 h h11 _x23 h2 h4 t h5
  have h13 : ¬ p true 4 5 := fun t => c105 h h11 _x23 h6 t h4 _x29
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h16 : ¬ p false 4 6 := fun t => c434 h h3 h9 h1 h14 h15 t
  have h17 : ¬ p false 2 6 := fun t => c482 h h3 h8 h15 h14 h1 t
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  exact c813 h h4 _x29 h5 h6 h19 h18
theorem c7272 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t _x18 _x20
  have h1 : ¬ p false 1 6 := fun t => c440 h _x4 _x2 _x7 t _x21 _x19
  have h2 : ¬ p false 2 6 := fun t => c392 h _x4 _x1 _x7 t _x21 _x19
  have h3 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t _x18 _x20
  exact c1162 h h3 _x9 _x10 h1 h0 _x13 _x14 h2
theorem c7273 (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x35 : p true 2 5) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c1162 h _x8 _x9 _x10 _x11 t _x13 _x14 _x15)
  have h3 : ¬ p true 0 5 := fun t => c473 h t _x25 h0 h1 _x36 _x35
  have h4 : ¬ p false 0 5 := fun t => c264 h t _x1 _x7 h2 _x18 _x21
  exact c5 h h4 h3
theorem c7274 (_x11 : p false 1 6) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c7157 h _x29 _x21 _x18 _x34 _x11 _x1 _x9 _x20 _x3 _x17 t _x2)
  exact c438 h h0 _x2 _x7 _x11 _x20 _x19
theorem c7275 (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c312 h t _x2 _x7 _x8 _x18 _x21
  exact c2266 h _x13 _x4 _x17 _x9 _x2 h0 _x14 _x7 _x10 _x8 _x6
theorem c7276 (_x19 : p false 4 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 4 6 := fun t => c813 h h0 _x29 h1 _x35 _x36 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : ¬ p true 5 6 := fun t => c817 h h0 _x29 h1 t _x36 h4
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : ¬ p false 2 5 := fun t => c386 h h11 h9 h10 t _x19 h3
  have h13 : ¬ p false 1 5 := fun t => c434 h h11 h8 h10 t _x19 h3
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c833 h h14 h0 h4 _x36 t h1
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c7272 h t h16 h13 h12 _x19 h3 h6 h8 h9 h10 _x13 _x9
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c113 h h18 t _x29 h14 _x35 h4
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c7274 h t h20 h16 _x19 h3 h6 h8 h9 h10 h4 _x29 _x9 _x17
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : ¬ p true 0 5 := fun t => c473 h t h18 h0 h22 _x36 _x35
  have h24 : ¬ p false 1 3 := fun t => c7275 h t h17 h16 h13 h12 h6 h8 h10 _x13 h11 _x9 _x17
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c7273 h h21 h24 t h18 h16 h13 h12 _x35 h6 _x36 h9 h10 _x13 _x9)
  exact c390 h h25 h9 h10 h26 h3 _x19
theorem c7278 (_x4 : p false 0 4) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t h1 h2
  have h4 : ¬ p false 3 4 := fun t => c198 h _x4 _x2 _x7 h0 h1 t
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  exact c3151 h _x32 h6 _x29 _x38 _x31 _x42 _x40 _x39 _x34 _x30 h5 _x41 _x35
theorem c7279 (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 0 4 := fun t => c7278 h t _x31 _x32 _x39 _x40 _x41 _x35 _x42 h4 _x1 _x7 _x34 _x29 h5 h6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c43 h h8 t _x29 h6 _x35 _x34
  have h10 : ¬ p true 0 3 := fun t => c113 h h8 t _x29 _x31 _x35 _x34
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c1153 h h9 _x23 h10 t _x32 _x39 _x41 _x42)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c7157 h _x29 h3 h1 _x34 h0 _x1 _x9 h2 h11 _x17 t h4)
  have h14 : ¬ p false 2 3 := fun t => c356 h h13 h11 t _x7 h0 h3
  have h15 : ¬ p true 2 3 := fun t => c137 h h12 h8 _x34 t _x29 _x31
  exact c12 h h14 h15
theorem c7280 (_x35 : p true 2 5) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 5 6 := fun t => c817 h h0 _x29 h1 t _x36 h2
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : ¬ p true 4 6 := fun t => c813 h h0 _x29 h1 _x35 _x36 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c7276 h t _x35 _x36 _x28 _x13 _x29 _x9 _x17
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c821 h h0 _x29 t _x36 _x35 h12
  have h14 : ¬ p true 1 6 := fun t => c815 h t _x29 h1 h12 h2 _x36
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : ¬ p true 1 5 := fun t => c7279 h t h14 h13 h12 h9 _x35 h3 h5 h7 h8 h2 _x29 _x9 _x17
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c296 h h6 h7 h17 h4 h15 t
  have h19 : ¬ p false 0 4 := fun t => c436 h t h6 h8 h17 h4 h10
  have h20 : ¬ p false 0 3 := fun t => c316 h t h6 h8 h17 h4 h15
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c1636 h h20 t h18 _x17 h19 _x9 _x13 h11)
  have h24 : ¬ p true 0 5 := fun t => c133 h t h22 h0 _x29 h21 _x35
  have h25 : ¬ p false 0 5 := fun t => c312 h t h6 h8 h23 h15 h4
  exact c5 h h25 h24
theorem c7281 (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c268 h t _x1 _x7 _x14 _x21 _x18
  have h1 : ¬ p false 1 3 := fun t => c284 h _x2 _x1 t _x18 _x21 _x14
  have h2 : ¬ p false 2 3 := fun t => c296 h _x2 _x1 _x10 _x21 _x18 t
  exact c1636 h h0 h1 h2 _x17 _x4 _x9 _x13 _x19
theorem c7282 (_x20 : p false 4 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c7280 h t _x36 _x28 _x13 _x29 _x9 _x17
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : ¬ p true 5 6 := fun t => c817 h h2 _x29 h3 t _x36 h4
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : ¬ p false 0 4 := fun t => c388 h t h9 h10 h1 h6 _x20
  have h13 : ¬ p false 4 5 := fun t => c386 h h11 h9 h10 h1 t _x20
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : ¬ p true 1 6 := fun t => c815 h t _x29 h3 h15 h4 _x36
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c7281 h t h13 h12 _x10 h1 h6 h8 h9 h10 _x13 _x9 _x17
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p true 0 5 := fun t => c713 h t h14 h4 _x36 h19 h3
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p false 0 3 := fun t => c7219 h t h13 h21 h12 h17 h1 h6 h10 _x13 h11 _x9 _x17
  exact c7220 h h18 h22 h13 h21 h12 h17 h1 _x13 h11 _x9 _x17
theorem c7283 (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p true 0 5 := fun t => c713 h t h3 h1 _x36 h0 h2
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c7219 h t _x19 h5 _x4 _x11 _x14 _x21 _x7 _x13 _x6 _x9 _x17
  exact c7220 h _x18 h6 _x19 h5 _x4 _x11 _x14 _x13 _x6 _x9 _x17
theorem c7284 (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c7280 h t _x36 _x28 _x13 _x29 _x9 _x17
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : ¬ p true 5 6 := fun t => c817 h h2 _x29 h3 t _x36 h4
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 1 6 := fun t => c815 h t _x29 h3 h12 h4 _x36
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c7283 h t h14 _x19 _x18 h1 h6 _x36 h10 _x13 h11 _x9 _x17)
  have h16 : ¬ p false 0 3 := fun t => c4853 h h4 h15 t h8 h9
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c1622 h h16 t _x17 _x18 _x9 _x13 _x19 _x20)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c1617 h h16 t _x17 _x18 _x9 _x13 _x19 _x20)
  exact c274 h h11 h9 h17 h18 h1 h6
theorem c7285 (_x4 : p false 0 4) (_x19 : p false 4 5) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c833 h t _x30 _x34 _x36 _x39 _x38
  have h1 : ¬ p true 5 6 := fun t => c817 h _x30 _x29 _x38 t _x36 _x34
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 0 3 := fun t => c4853 h _x34 _x4 t h3 _x1
  have h5 : ¬ p false 1 6 := fun t => c440 h _x4 h3 _x7 t h2 _x19
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : ¬ p true 0 1 := fun t => c169 h h6 t _x30 _x34 _x36 _x39
  have h9 : ¬ p true 0 6 := fun t => c231 h t h6 _x29 _x30 _x34 _x36
  have h10 : ¬ p true 4 5 := fun t => c815 h h7 _x29 _x38 t _x34 _x36
  have h11 : ¬ p true 0 4 := fun t => c233 h t h6 _x29 h7 _x36 _x34
  exact c1099 h h8 _x23 h11 h9 h0 _x35 h10 h1
theorem c7286 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c1620 h _x3 t _x17 _x18 _x4 _x9 _x13 _x20)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1625 h _x3 t _x17 _x18 _x4 _x9 _x13 _x20)
  exact c274 h _x6 _x1 h1 h0 _x14 _x21
theorem c7287 (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c7282 h t _x10 _x36 _x28 _x13 _x29 _x9 _x17
  have h1 : ¬ p true 2 5 := fun t => c7280 h t _x36 _x28 _x13 _x29 _x9 _x17
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : ¬ p true 5 6 := fun t => c817 h h3 _x29 h4 t _x36 h5
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c7284 h t _x18 h0 _x36 _x28 _x13 _x29 _x9 _x17)
  have h14 : ¬ p false 0 4 := fun t => c7285 h t h13 h12 h1 _x36 h8 h9 h10 h5 _x29 h3 h4
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c7286 h t h14 _x18 h0 h2 h7 h9 _x13 h11 _x9 _x17)
  have h16 : ¬ p false 2 3 := fun t => c354 h h11 h15 t h10 _x10 h7
  have h17 : ¬ p false 1 3 := fun t => c346 h h11 h15 t h10 h2 h7
  exact c1615 h h17 h16 _x17 _x18 h14 _x9 _x13 h0
theorem c7288 (_x10 : p false 1 5) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c7280 h t _x36 _x28 _x13 _x29 _x9 _x17
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : ¬ p true 5 6 := fun t => c817 h h2 _x29 h3 t _x36 h4
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : ¬ p false 4 6 := fun t => c7282 h t _x10 _x36 _x28 _x13 _x29 _x9 _x17
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c7287 h t _x10 _x36 _x28 _x13 _x29 _x9 _x17)
  have h15 : ¬ p false 0 3 := fun t => c268 h t h9 h10 h1 h6 h14
  have h16 : ¬ p false 1 3 := fun t => c284 h h8 h9 t h14 h6 h1
  have h17 : ¬ p false 2 3 := fun t => c296 h h8 h9 _x10 h6 h14 t
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c1635 h h15 h16 h17 _x17 t _x9 _x13 h12)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c7210 h h17 h15 _x10 h8 t h12 h1 h10 _x13 h11 _x9 _x17)
  have h22 : ¬ p true 0 6 := fun t => c231 h t h18 _x29 h2 h4 _x36
  have h23 : ¬ p true 0 1 := fun t => c175 h h18 t h2 h13 _x36 h20
  have h24 : ¬ p false 1 6 := fun t => c440 h h19 h8 h10 t h6 h21
  have h25 : ¬ p true 1 5 := fun t => c847 h t h2 h13 _x36 h20 h3
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h27 : ¬ p true 4 5 := fun t => c815 h h26 _x29 h3 t h4 _x36
  have h28 : ¬ p true 0 4 := fun t => c233 h t h18 _x29 h26 _x36 h4
  exact c1099 h h23 h7 h28 h22 h25 h0 h27 h5
theorem c7289 (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x31 : p true 1 5) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c833 h _x31 _x30 _x34 _x36 t _x38
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : ¬ p false 4 6 := fun t => c386 h _x6 _x1 h4 h2 _x19 t
  have h6 : ¬ p false 3 4 := fun t => c650 h _x6 h3 h2 _x19 t h1
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h9 : ¬ p true 2 3 := fun t => c847 h _x31 _x30 h7 _x36 t _x38
  have h10 : ¬ p true 1 6 := fun t => c857 h t _x31 _x38 h8 _x34 _x36
  exact c1605 h _x23 _x28 h9 _x35 _x27 h10 h0 _x42
theorem c7290 (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 5 6 := fun t => c817 h h6 _x29 h7 t _x36 h4
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 2 5 := fun t => c7280 h t _x36 _x28 _x13 _x29 _x9 _x17
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c7288 h t _x36 _x28 _x13 _x29 _x9 _x17
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c833 h h13 h6 h4 _x36 t h7
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c268 h t h2 h3 h11 h9 h15
  have h17 : ¬ p false 1 3 := fun t => c284 h h1 h2 t h15 h9 h11
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : ¬ p true 0 6 := fun t => c231 h t h18 _x29 h6 h4 _x36
  have h20 : ¬ p false 4 5 := fun t => c7289 h t h19 h13 h10 h8 _x36 h0 h2 _x28 h4 h5 h6 h7
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h22 : ¬ p true 1 6 := fun t => c815 h t _x29 h7 h21 h4 _x36
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c1605 h h0 _x28 t h10 h19 h22 h14 h8)
  have h25 : ¬ p true 0 5 := fun t => c119 h t h18 h24 h4 h6 h13
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h25)
  have h27 : ¬ p false 2 3 := fun t => c302 h h26 h2 h23 h15 t h11
  exact c7249 h h16 h23 _x17 h17 h11 h26 h27 h2 h3 _x13 h5 _x9
theorem c7291 (_x5 : p false 0 5) (_x11 : p false 1 6) (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c302 h _x5 _x1 _x11 _x18 t _x14
  exact c7249 h _x3 _x11 _x17 _x8 _x14 _x5 h0 _x1 _x7 _x13 _x6 _x9
theorem c7292 (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x31 : p true 1 5) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c1605 h _x23 _x28 _x33 _x35 _x27 _x32 t _x42)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1604 h _x23 _x28 _x33 _x35 _x27 _x32 t _x42)
  exact c583 h _x26 _x24 h0 h1 _x30 _x31
theorem c7293 (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x31 : p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 0 3 := fun t => c268 h t h0 h2 h1 h3 _x18
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c284 h h7 h0 t _x18 h3 h1
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h14 : ¬ p false 0 5 := fun t => c7291 h t h13 h8 h4 h1 _x18 h0 h2 _x13 h10 _x9 _x17
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c119 h h15 h5 t h9 h11 _x31
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c7292 h t h16 h15 _x32 h5 _x42 _x31 _x35 h6 _x28 h11)
  have h18 : ¬ p true 4 6 := fun t => c615 h h17 h15 h12 _x29 h11 t
  have h19 : ¬ p true 3 6 := fun t => c619 h h17 h15 _x40 h11 _x29 t
  exact c1602 h h6 _x28 h16 _x35 _x32 h19 h18 _x42
theorem c7294 (_x26 : p true 0 5) (_x27 : ¬ p true 0 6) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x31 : p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 2 3 := fun t => c119 h _x26 _x24 t _x34 _x30 _x31
  have h1 : ¬ p true 4 6 := fun t => c559 h _x26 _x24 _x29 _x32 t _x40
  have h2 : ¬ p true 3 6 := fun t => c579 h _x26 _x24 t _x32 _x30 _x40
  exact c1603 h _x23 _x28 h0 _x35 _x27 h2 h1 _x42
theorem c7295 (_x42 : ¬ p true 5 6) (_x10 : ¬ p false 1 5) (_x35 : ¬ p true 2 5) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : ¬ p false 0 3 := fun t => c268 h t h5 h6 h1 h11 _x18
  have h13 : ¬ p false 1 3 := fun t => c284 h h4 h5 t _x18 h11 h1
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c7293 h t _x42 h0 _x35 h2 _x18 _x28 _x13 _x29 _x9 _x17)
  have h16 : ¬ p true 0 6 := fun t => c575 h t h14 h10 h2 h9 h15
  have h17 : ¬ p true 0 5 := fun t => c7294 h t h16 h15 h14 _x42 h0 _x35 h2 h3 _x28 h7 _x29 h9
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c264 h h18 h5 h6 t _x18 h11
  have h20 : ¬ p false 1 6 := fun t => c7291 h h18 t h13 h12 h1 _x18 h5 h6 _x13 h8 _x9 _x17
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c1632 h h12 h13 h19 _x17 _x9 _x13 _x19 t)
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c1636 h h12 h13 h19 _x17 t _x9 _x13 _x19)
  exact c6199 h h22 _x10 h12 h20 h21 h11 _x18 h5 h1 h19 h4 _x17
end A5.SevenCert
