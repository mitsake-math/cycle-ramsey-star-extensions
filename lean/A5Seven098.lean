import A5Seven097
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c21128 (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x5 : ¬ p false 0 5) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 1 3 := fun t => c10284 h h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c808 h h1 h7 h0 _x20 t _x14
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c1518 h _x2 _x12 _x13 h8 _x5 t _x19 _x21)
  have h11 : ¬ p true 3 6 := fun t => c739 h h2 h5 h3 h4 h9 t
  have h12 : ¬ p false 3 6 := fun t => c19020 h _x20 t _x9 h10 _x14
  exact c18 h h12 h11
theorem c21129 (_x23 : p true 0 2) (_x5 : ¬ p false 0 5) (_x20 : p false 4 6) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c808 h h3 h9 h2 _x20 t _x14
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c17241 h _x20 h10 h1 h9 t)
  have h12 : ¬ p false 4 5 := fun t => c18898 h h11 h2 h6 _x14 t
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p false 2 4 := fun t => c60 h h6 h11 h3 _x14 t h2
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p false 1 6 := fun t => c21127 h t _x5 _x20 h6 _x21 _x14
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c501 h h0 h7 h13 h15 t h17
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h21 : ¬ p true 0 1 := fun t => c429 h _x23 t h17 h20 h13 h15
  have h22 : ¬ p true 1 4 := fun t => c445 h h7 _x23 h15 t h17 h20
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h24 : ¬ p false 0 2 := fun t => c100 h h6 t _x14 h3 h23 h2
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c21128 h t h24 h23 h12 h14 _x5 _x20 _x21 _x14)
  have h26 : ¬ p false 0 4 := fun t => c58 h t h11 h3 _x14 h25 h2
  have h27 : ¬ p false 3 6 := fun t => c848 h h3 h23 _x20 t h25 _x14
  have h28 : p true 0 4 := Classical.byContradiction (fun t => c4 h h26 t)
  have h29 : p true 3 6 := Classical.byContradiction (fun t => c18 h h27 t)
  have h30 : ¬ p true 3 5 := fun t => c713 h h7 h28 h15 h19 h29 t
  have h31 : ¬ p true 2 3 := fun t => c709 h h7 h28 h15 t h29 h20
  exact c1261 h h21 h18 h22 h5 _x24 h31 h4 h30
theorem c21130 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x13 : ¬ p false 2 4) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p false 3 6 := fun t => c14306 h _x2 t _x11 _x14 _x1 _x3 _x13 _x21 h2 _x15 h0 _x8
  have h4 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  exact c14293 h _x2 h3 _x14 h4 _x1 _x3 h1 _x13 _x21 h2 _x15 h0 _x8
theorem c21131 (_x5 : ¬ p false 0 5) (_x20 : p false 4 6) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c808 h h1 h6 h2 _x20 t _x14
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c17241 h _x20 h7 h0 h6 t)
  have h9 : ¬ p false 2 4 := fun t => c60 h h3 h8 h1 _x14 t h2
  have h10 : ¬ p false 1 6 := fun t => c21127 h t _x5 _x20 h3 _x21 _x14
  have h11 : ¬ p true 0 2 := fun t => c21129 h t _x5 _x20 _x24 _x21 _x14
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  exact c21130 h h12 h8 _x21 h6 h10 h7 h3 _x14 h9
theorem c21132 (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p false 1 4 := fun t => c19031 h h1 t _x5 _x3 _x14
  have h4 : ¬ p false 2 4 := fun t => c18922 h h0 h1 t _x3 _x5
  have h5 : ¬ p false 4 5 := fun t => c18952 h h0 h1 t _x2 _x3
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c17295 h h3 _x5 h4 _x3 _x21 h5 _x14 _x15 h2 t)
  have h7 : ¬ p false 3 5 := fun t => c18994 h h0 h1 _x2 t h6
  have h8 : ¬ p false 1 3 := fun t => c19000 h h1 _x5 h6 _x14 t
  have h9 : ¬ p true 1 3 := fun t => c6727 h h7 h2 t
  exact c8 h h8 h9
theorem c21133 (_x29 : p true 1 3) (_x23 : p true 0 2) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : ¬ p true 3 6 := fun t => c211 h h0 _x23 h6 h5 _x29 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 2 3 := fun t => c20379 h h0 h5 t h4 _x29 _x23 h8
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c18927 h h2 h1 h10 _x5 t
  have h12 : ¬ p false 4 5 := fun t => c18954 h h2 _x20 t h8 h10
  exact c1830 h h11 _x9 _x13 h12 h3 _x11 _x15 _x21
theorem c21134 (_x20 : p false 4 6) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c21131 h t _x20 _x24 _x21 _x14)
  have h5 : ¬ p false 2 4 := fun t => c18922 h h0 h2 t h3 h4
  have h6 : ¬ p false 1 6 := fun t => c568 h h4 h3 h2 _x20 t h0
  have h7 : ¬ p false 1 4 := fun t => c19031 h h2 t h4 h3 _x14
  have h8 : ¬ p false 2 6 := fun t => c688 h h4 h3 h2 _x20 t _x14
  have h9 : ¬ p false 0 2 := fun t => c21132 h t h8 h4 h3 _x21 _x14
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c21133 h t h10 h8 h7 h6 h5 h4 _x20 _x21
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c19000 h h2 h4 t _x14 h12
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c17241 h _x20 h8 h1 h12 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c1830 h h13 h7 h5 t h1 h6 h8 _x21)
  exact c18898 h h14 h2 h3 _x14 h15
theorem c21135 (_x5 : p false 0 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x13 : ¬ p false 2 4) (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : ¬ p false 4 6 := fun t => c21134 h t _x24 _x21 _x14
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : ¬ p false 1 4 := fun t => c19031 h h1 t _x5 h8 _x14
  have h11 : ¬ p false 0 4 := fun t => c19000 h h1 _x5 t _x14 _x8
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c17295 h h10 _x5 _x13 h8 _x21 t _x14 _x15 h0 h11)
  have h15 : ¬ p false 0 1 := fun t => c18898 h t h1 h8 _x14 h14
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c397 h t h16 h12 h5 h4 h9
  have h18 : ¬ p true 2 5 := fun t => c395 h h2 h16 h12 h5 t h9
  have h19 : ¬ p true 4 5 := fun t => c401 h _x23 h16 h12 t h9 h4
  have h20 : p true 1 3 := Classical.byContradiction (fun t => c14461 h h18 h16 t h5 _x23 h7 h17 h12 _x24 h4 h2 h3)
  have h21 : ¬ p true 2 3 := fun t => c203 h h2 _x23 t h20 h12 h7
  exact c15859 h _x23 h19 _x24 h3 h4 h18 h9 h21 h13 h12 h20
theorem c21136 (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 4 6 := fun t => c21134 h t _x24 _x21 _x14
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p false 0 1 := fun t => c18898 h t h0 h2 _x14 _x19
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c1124 h h3 _x2 _x4 _x5 t _x15 h1 _x21)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c1122 h h3 _x2 _x4 _x5 _x15 t h1 _x21)
  exact c18957 h h5 h0 h4 _x19 _x14
theorem c21137 (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c1250 h _x22 _x28 h1 _x32 _x24 _x33 h0 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c1251 h _x22 _x28 h1 _x32 _x24 _x33 h0 t)
  exact c713 h _x26 _x25 _x34 _x36 h2 h3
theorem c21138 (_x30 : p true 1 4) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 0 1 := fun t => c397 h _x26 t _x30 _x34 _x36 _x42
  have h4 : ¬ p true 1 6 := fun t => c445 h _x26 _x23 _x34 _x30 t _x42
  have h5 : ¬ p true 1 2 := fun t => c433 h _x26 _x23 t _x30 _x41 _x42
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c21137 h t h5 h4 h3 _x25 _x26 _x36 _x34 _x24)
  have h7 : ¬ p true 3 6 := fun t => c739 h h0 _x26 _x40 _x34 h6 t
  have h8 : ¬ p true 3 5 := fun t => c725 h h0 _x25 _x40 t h6 _x36
  exact c1248 h h3 h5 h2 h4 _x24 h1 h8 h7
theorem c21139 (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 3 6 := fun t => c739 h h0 _x26 _x40 _x34 _x33 t
  have h4 : ¬ p true 1 2 := fun t => c14162 h _x40 _x38 _x33 _x22 h2 _x34 _x30 _x24 _x26 h0 h1 t
  exact c1258 h _x22 h4 _x30 h2 _x24 h1 _x38 h3
theorem c21140 (_x33 : p true 2 3) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 1 4 := fun t => c21138 h t _x40 _x25 _x26 _x36 _x34 _x23 _x41 _x24 _x42
  have h3 : ¬ p true 3 5 := fun t => c725 h h1 _x25 _x40 t _x33 _x36
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c21139 h t h3 _x33 h2 _x40 _x26 _x34 _x24)
  have h5 : ¬ p true 1 2 := fun t => c385 h _x26 h4 t _x34 _x41 _x42
  have h6 : ¬ p true 1 6 := fun t => c429 h _x23 h4 t _x42 _x40 _x34
  exact c17345 h _x26 h3 h1 _x24 h6 _x34 h2 h5 h0 _x23 _x40 _x36
theorem c21141 (_x22 : p true 0 1) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 2 3 := fun t => c21140 h t _x40 _x25 _x26 _x36 _x34 _x23 _x41 _x24 _x42
  have h4 : ¬ p true 1 4 := fun t => c21138 h t _x40 _x25 _x26 _x36 _x34 _x23 _x41 _x24 _x42
  have h5 : ¬ p true 1 2 := fun t => c385 h _x26 _x22 t _x34 _x41 _x42
  have h6 : ¬ p true 1 6 := fun t => c429 h _x23 _x22 t _x42 _x40 _x34
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c1241 h h5 h4 h1 h6 _x24 h3 h0 t)
  exact c17347 h h7 _x24 h6 h4 h5 _x42 h1 _x23 _x40 _x36 h2 _x25
theorem c21142 (_x39 : ¬ p true 3 6) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c1260 h _x22 t _x30 h0 _x24 _x33 h1 _x39)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c1245 h _x22 _x30 h0 t _x24 _x33 h1 _x39)
  exact c13087 h _x41 _x34 _x39 h1 _x26 _x42 _x40 h3 h2
theorem c21143 (_x40 : p true 4 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 4 := fun t => c21138 h t _x40 _x25 _x26 _x36 _x34 _x23 _x41 _x24 _x42
  have h3 : ¬ p true 2 3 := fun t => c21140 h t _x40 _x25 _x26 _x36 _x34 _x23 _x41 _x24 _x42
  have h4 : ¬ p true 0 1 := fun t => c21141 h t _x40 _x25 _x26 _x36 _x34 _x23 _x41 _x24 _x42
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c21142 h t h4 h3 h2 _x40 _x26 _x34 _x41 _x24 _x42)
  have h6 : ¬ p true 3 5 := fun t => c713 h _x26 _x25 _x34 _x36 h5 t
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c1261 h h4 t h2 h0 _x24 h3 h1 h6)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c1246 h h4 h2 h0 t _x24 h3 h1 h6)
  exact c439 h _x26 _x23 h7 h8 _x41 _x40
theorem c21144 (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x2 : ¬ p false 0 2) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 4 6 := fun t => c21134 h t _x24 _x21 _x14
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : ¬ p false 4 5 := fun t => c21136 h t _x4 _x5 _x15 _x2 _x24 _x21 _x14
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  exact c21143 h h8 h6 h5 h0 h1 _x34 h2 h4 _x24
theorem c21145 (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x13 : ¬ p false 2 4) (_x2 : ¬ p false 0 2) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : ¬ p false 0 5 := fun t => c21135 h t _x8 _x15 _x13 h3 _x24 _x21 _x14
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c21144 h t h5 _x15 h2 _x2 _x24 _x21 _x14)
  have h7 : ¬ p false 4 5 := fun t => c19010 h h4 h6 _x8 _x14 t
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h6 _x8 t)
  have h9 : ¬ p false 2 3 := fun t => c58 h h6 h8 h0 _x14 t h1
  have h10 : ¬ p false 3 5 := fun t => c18995 h h6 h1 t _x14 h8
  exact c1518 h _x2 h9 _x13 _x15 h5 h10 h7 _x21
theorem c21146 (_x15 : ¬ p false 2 6) (_x13 : ¬ p false 2 4) (_x2 : ¬ p false 0 2) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p false 4 6 := fun t => c21134 h t _x24 _x21 _x14
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : ¬ p false 1 3 := fun t => c21145 h t _x15 _x13 _x2 _x24 _x21 _x14
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t h13
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c19031 h h2 t h15 h9 _x14
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c211 h h4 h6 h5 h17 h13 t
  have h19 : ¬ p true 2 3 := fun t => c203 h h4 h6 t h13 h17 h8
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : ¬ p false 1 6 := fun t => c18888 h h20 h9 _x14 h15 t
  have h23 : ¬ p false 0 4 := fun t => c18927 h h0 h2 h21 h15 t
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c1830 h h23 h16 _x13 t h1 h22 _x15 _x21)
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h23 t)
  have h27 : ¬ p true 2 5 := fun t => c457 h h26 h6 t h10 h24 h17
  have h28 : ¬ p false 0 1 := fun t => c18898 h t h2 h9 _x14 h25
  have h29 : p true 4 5 := Classical.byContradiction (fun t => c15859 h h6 t _x24 h3 h11 h27 h10 h19 h26 h17 h13)
  exact c17360 h h24 h9 h5 h6 h29 _x14 h8 h11 h4 h28
theorem c21147 (_x5 : p false 0 5) (_x15 : p false 2 6) (_x13 : ¬ p false 2 4) (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p false 1 4 := fun t => c19031 h h3 t _x5 h7 _x14
  have h10 : ¬ p false 3 6 := fun t => c18923 h h0 t h7 _x5 _x15
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : ¬ p true 1 3 := fun t => c211 h h1 _x23 h6 h11 t h12
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c19000 h h3 _x5 t _x14 h14
  have h16 : ¬ p false 1 6 := fun t => c352 h _x5 h7 h14 t _x15 _x14
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c1829 h h15 h9 _x13 t h2 h16 h10 _x21)
  have h20 : ¬ p true 2 3 := fun t => c209 h h17 _x23 t h12 h18 h11
  have h21 : ¬ p true 0 5 := fun t => c445 h t _x23 h6 h11 h18 h8
  have h22 : ¬ p true 2 5 := fun t => c457 h h17 _x23 t h8 h18 h11
  have h23 : ¬ p false 0 1 := fun t => c18898 h t h3 h7 _x14 h19
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c1711 h _x24 h13 h20 h5 h21 h4 h22 t)
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1 h h23 t)
  exact c429 h _x23 h25 h18 h8 h24 h6
theorem c21148 (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x2 : ¬ p false 0 2) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c21146 h t _x13 _x2 _x24 _x21 _x14)
  have h4 : ¬ p false 0 5 := fun t => c21147 h t h3 _x13 h2 _x24 _x21 _x14
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c10284 h h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c21134 h t _x24 _x21 _x14
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h10 : ¬ p false 0 1 := fun t => c18898 h t h1 h9 _x14 _x19
  have h11 : ¬ p false 3 6 := fun t => c18953 h h0 t h1 h3 _x19
  have h12 : ¬ p false 1 6 := fun t => c806 h t h7 h1 _x19 _x14 h3
  have h13 : ¬ p false 0 4 := fun t => c19010 h h9 t h7 _x14 _x19
  exact c1123 h h10 _x2 h13 h4 h12 h11 h8 _x21
theorem c21149 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x13 : ¬ p false 2 4) (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 1 3 := fun t => c10284 h h3 t
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c1024 h _x1 _x2 _x5 h2 t _x13 _x19 _x20)
  have h10 : ¬ p false 3 6 := fun t => c840 h h0 h9 h1 t _x15 _x14
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c19102 h h1 h10 _x4 _x2 t _x14 _x20 h9 _x21 _x1)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : ¬ p false 3 5 := fun t => c15125 h h9 h2 _x14 _x5 h11 t _x1 _x15 _x2 _x19 _x13 h5
  have h14 : ¬ p true 3 5 := fun t => c643 h h3 h7 h6 h8 h12 t
  exact c17 h h13 h14
theorem c21150 (_x1 : p false 0 1) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : ¬ p false 3 6 := fun t => c288 h h4 _x1 h0 _x14 _x15 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c643 h _x26 _x23 _x34 _x41 h6 t
  have h8 : ¬ p true 2 3 := fun t => c739 h h1 _x26 _x40 _x34 t h6
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h10 : ¬ p false 1 6 := fun t => c300 h h4 _x1 t _x15 _x14 h9
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c445 h _x26 _x23 _x34 t h11 _x42
  have h13 : ¬ p true 1 2 := fun t => c501 h h1 _x26 _x40 _x34 t h11
  have h14 : ¬ p true 0 1 := fun t => c429 h _x23 t h11 _x42 _x40 _x34
  exact c1261 h h14 h13 h12 h3 _x24 h8 h2 h7
theorem c21151 (_x13 : ¬ p false 2 4) (_x2 : ¬ p false 0 2) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p false 4 6 := fun t => c21134 h t _x24 _x21 _x14
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c21146 h t _x13 _x2 _x24 _x21 _x14)
  have h6 : ¬ p false 0 5 := fun t => c21147 h t h5 _x13 h0 _x24 _x21 _x14
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c21148 h t _x13 _x2 _x24 _x21 _x14
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p false 0 1 := fun t => c21150 h t h11 h7 h5 h4 h0 h2 _x24 h3 _x14
  have h13 : ¬ p false 0 4 := fun t => c17144 h t h9 h12
  exact c21149 h h12 h13 h10 h6 h5 _x13 _x2 h1 _x21 _x14
theorem c21152 (_x34 : p true 2 4) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x22 : p true 0 1) (_x13 : p false 2 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 1 6 := fun t => c429 h _x23 _x22 t _x42 _x40 _x34
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c852 h h3 h0 _x14 _x13 h1 t
  have h5 : ¬ p false 3 5 := fun t => c856 h h3 h0 t h1 _x13 _x15
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  exact c643 h _x26 _x23 _x34 _x41 h6 h7
theorem c21153 (_x11 : p false 1 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x13 : p false 2 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h4 : ¬ p false 3 6 := fun t => c852 h _x11 h0 _x14 _x13 h1 t
  have h5 : ¬ p false 3 5 := fun t => c856 h _x11 h0 t h1 _x13 _x15
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h8 : ¬ p true 2 3 := fun t => c631 h _x26 _x23 t h6 _x41 _x40
  have h9 : ¬ p true 1 4 := fun t => c523 h _x26 _x22 t _x41 h6 h7
  have h10 : ¬ p true 2 6 := fun t => c661 h _x25 _x23 t h6 h7 _x40
  have h11 : ¬ p true 1 6 := fun t => c541 h _x25 _x22 t h6 h7 _x40
  have h12 : ¬ p true 2 5 := fun t => c649 h _x25 _x23 t h7 h6 _x41
  exact c1187 h h3 h9 h2 h11 h8 _x34 h12 h10
theorem c21154 (_x40 : p true 4 5) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c21151 h t _x2 _x24 _x21 _x14)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h7 : ¬ p false 0 5 := fun t => c18922 h h1 h0 h5 h6 t
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c112 h t h6 h10 h1 _x14 h5
  have h12 : ¬ p false 0 1 := fun t => c60 h h6 t h1 _x14 h5 h0
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h12)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h16 : ¬ p false 4 6 := fun t => c21134 h t _x24 _x21 _x14
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h19 : ¬ p true 2 4 := fun t => c21152 h t _x40 _x15 h8 h14 h5 h15 h17 h18 _x14
  have h20 : ¬ p false 1 6 := fun t => c21153 h t h19 _x40 _x15 h8 h13 h14 h5 h15 h17 _x14
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c1123 h h12 _x2 h11 h7 h20 t h16 _x21)
  have h23 : ¬ p true 1 2 := fun t => c441 h h13 h15 t h21 h18 _x40
  have h24 : ¬ p true 2 5 := fun t => c425 h h15 h14 h21 h17 _x40 t
  have h25 : ¬ p false 1 4 := fun t => c840 h h1 t h0 h22 _x15 _x14
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  have h27 : ¬ p true 2 6 := fun t => c17353 h h21 h26 h6 h5 h3 h15 _x40 t h2 h12
  have h28 : p true 3 5 := Classical.byContradiction (fun t => c1441 h h23 h19 h24 h27 _x24 h9 h4 t)
  exact c17500 h h14 _x24 h24 h23 h21 h18 h28 h19 h13 h9 h27 _x40
theorem c21155 (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c21151 h t _x2 _x24 _x21 _x14)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : ¬ p false 0 5 := fun t => c18922 h h0 h1 h2 h3 t
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c10284 h h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c112 h t h3 h7 h0 _x14 h2
  have h9 : ¬ p false 0 1 := fun t => c60 h h3 t h0 _x14 h2 h1
  have h10 : ¬ p false 4 6 := fun t => c21134 h t _x24 _x21 _x14
  have h11 : ¬ p true 4 5 := fun t => c21154 h t _x15 _x2 _x24 _x21 _x14
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c18953 h h0 t h1 _x15 h12
  have h14 : ¬ p false 1 6 := fun t => c806 h t h7 h1 h12 _x14 _x15
  exact c1123 h h9 _x2 h8 h4 h14 h13 h10 _x21
theorem c21156 (_x2 : ¬ p false 0 2) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c21151 h t _x2 _x24 _x21 _x14)
  have h5 : ¬ p false 0 1 := fun t => c60 h h3 t h1 _x14 h4 h0
  have h6 : ¬ p false 0 5 := fun t => c18922 h h1 h0 h4 h3 t
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c112 h t h3 h9 h1 _x14 h4
  have h11 : ¬ p false 2 6 := fun t => c21155 h t _x2 _x24 _x21 _x14
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t h11 h2 h9 h5)
  exact c21136 h h12 h10 h6 h11 _x2 _x24 _x21 _x14
theorem c21157 (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c21156 h t _x24 _x21 _x14)
  have h5 : ¬ p false 0 4 := fun t => c18026 h t h3 h4 _x8
  have h6 : ¬ p false 4 5 := fun t => c18952 h h2 h1 t h4 h3
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c17367 h h6 _x15 h0 _x8 t)
  have h8 : ¬ p false 2 4 := fun t => c60 h h3 h7 h2 _x14 t h1
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c21130 h h4 h7 _x21 _x8 t _x15 h3 _x14 h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c14293 h h4 t _x14 h5 h7 h3 h0 h8 _x21 h2 _x15 h1 _x8)
  exact c332 h h3 h4 _x14 h2 h9 h10
theorem c21158 (_x1 : p false 0 1) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h4 : ¬ p false 4 5 := fun t => c18952 h h1 h0 t _x2 _x3
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 _x14 h1 t h0
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 3 6 := fun t => c288 h _x3 _x1 h1 _x14 _x15 t
  have h9 : ¬ p false 3 5 := fun t => c20000 h _x3 _x2 _x14 t _x1 _x8 h3 h4
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  exact c2371 h h7 h2 h11 h10 h5 _x41 _x42
theorem c21159 (_x23 : p true 0 2) (_x13 : p false 2 4) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h7 : ¬ p false 4 5 := fun t => c18952 h h1 h0 t _x2 h6
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c17289 h _x23 _x13 h6 _x42 h4 _x2 h8 _x41 t _x22
  have h10 : ¬ p true 1 2 := fun t => c431 h h2 _x23 t _x30 h8 _x42
  have h11 : ¬ p true 2 5 := fun t => c405 h _x23 _x22 _x30 _x41 _x42 t
  have h12 : ¬ p true 2 4 := fun t => c445 h _x26 _x23 t _x30 _x32 _x42
  exact c1441 h h10 h12 h11 h9 _x24 h5 h3 _x38
theorem c21160 (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c16396 h h0 _x24 t _x23 _x36 _x30 _x26 _x34 _x41 h2 _x22)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c13465 h _x24 _x30 _x23 _x36 t _x34 _x40 _x22 h1 h0 h2)
  exact c467 h h1 _x25 _x30 h3 h4 _x42
theorem c21161 (_x18 : ¬ p false 3 6) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c18026 h t h5 _x2 h7
  have h9 : ¬ p false 4 5 := fun t => c18952 h h1 h0 t _x2 h5
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h5 _x2)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h15 : ¬ p true 3 5 := fun t => c2371 h h11 h3 t h14 h10 _x41 h13
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c340 h h5 _x2 _x15 t h1 h16
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c1829 h h8 _x9 t h9 h2 h17 _x18 _x21)
  have h20 : ¬ p true 0 2 := fun t => c21159 h t h19 h18 h15 _x22 _x26 h11 _x2 _x41 _x24 h13
  have h21 : ¬ p true 2 6 := fun t => c16549 h _x26 h11 _x24 h20 h10 h18 _x41 h14 t h6 _x22
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c21160 h t h21 h20 _x22 _x26 h10 h11 h12 _x41 _x24 h13)
  have h23 : ¬ p true 1 2 := fun t => c385 h _x26 _x22 t h22 _x41 h13
  have h24 : ¬ p true 2 5 := fun t => c395 h h3 _x22 h11 h22 t h13
  exact c1451 h h20 h23 h24 h21 _x24 h6 h4 h15
theorem c21162 (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h3 : ¬ p true 2 6 := fun t => c16549 h _x26 _x30 _x24 _x23 _x40 _x32 _x41 _x39 t h2 _x22
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c21160 h t h3 _x23 _x22 _x26 _x40 _x30 _x25 _x41 _x24 _x42)
  have h5 : ¬ p true 1 2 := fun t => c385 h _x26 _x22 t h4 _x41 _x42
  have h6 : ¬ p true 2 5 := fun t => c395 h h0 _x22 _x30 h4 t _x42
  exact c1451 h _x23 h5 h6 h3 _x24 h2 h1 _x38
theorem c21163 (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h3 : ¬ p true 1 2 := fun t => c431 h h0 _x23 t _x30 _x40 _x42
  have h4 : ¬ p true 2 6 := fun t => c401 h _x23 _x22 _x30 _x40 _x42 t
  have h5 : ¬ p true 2 5 := fun t => c405 h _x23 _x22 _x30 _x41 _x42 t
  have h6 : ¬ p true 2 4 := fun t => c445 h _x26 _x23 t _x30 _x32 _x42
  exact c1441 h h3 h6 h5 h4 _x24 h2 h1 _x38
theorem c21164 (_x34 : ¬ p true 2 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 0 2 := fun t => c21163 h t _x38 _x32 _x22 _x26 _x40 _x30 _x41 _x24 _x42
  have h2 : ¬ p true 3 6 := fun t => c21162 h h1 t _x38 _x32 _x22 _x26 _x40 _x30 _x25 _x41 _x24 _x42
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c8040 h _x34 _x40 h1 t _x24 h0 _x22 _x38 h2 _x41 _x26)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c21160 h _x34 t h1 _x22 _x26 _x40 _x30 _x25 _x41 _x24 _x42)
  exact c421 h _x25 _x22 _x32 h4 h3 _x40
theorem c21165 (_x23 : ¬ p true 0 2) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 3 6 := fun t => c21162 h _x23 t _x38 _x32 _x22 _x26 _x40 _x30 _x25 _x41 _x24 _x42
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c21164 h t _x38 _x32 _x22 _x26 _x40 _x30 _x25 _x41 _x24 _x42)
  have h4 : ¬ p true 1 2 := fun t => c385 h _x26 _x22 t h3 _x41 _x42
  have h5 : ¬ p true 2 6 := fun t => c419 h _x26 _x22 _x32 t h3 _x40
  have h6 : ¬ p true 2 5 := fun t => c395 h h1 _x22 _x30 h3 t _x42
  exact c1448 h _x23 h4 h6 h5 _x24 h0 _x38 h2
theorem c21166 (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c21163 h t _x38 _x32 _x22 _x26 _x40 _x30 _x41 _x24 _x42
  exact c21165 h h0 _x38 _x42 _x32 _x22 _x26 _x40 _x30 _x25 _x41 _x24
theorem c21167 (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c21166 h t _x32 h2 _x26 _x40 _x30 _x25 _x41 _x24 _x42)
  have h4 : ¬ p true 3 6 := fun t => c523 h _x26 h2 _x30 _x41 t h3
  have h5 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c17850 h _x26 _x42 h0 h4 h3 _x41 h1 _x30 _x24 _x1 _x23 h5 t)
  have h7 : ¬ p true 1 2 := fun t => c469 h _x26 _x25 _x30 t h6 _x42
  have h8 : ¬ p true 2 5 := fun t => c403 h _x26 h2 _x30 _x41 h6 t
  have h9 : ¬ p true 2 4 := fun t => c397 h _x26 h2 _x30 t h6 _x42
  exact c18217 h _x24 h7 h9 _x30 _x26 h5 _x41 h8 _x23 _x32 h2 h6 _x40
theorem c21168 (_x26 : p true 0 5) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c21156 h t _x24 _x21 _x14)
  have h6 : ¬ p false 4 5 := fun t => c18952 h h1 h0 t h5 h4
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c100 h h4 h5 _x14 h1 t h0
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h4 h5)
  have h11 : ¬ p false 4 6 := fun t => c21134 h t _x24 _x21 _x14
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h14 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c21157 h t h15 _x24 _x21 _x14)
  have h17 : ¬ p false 0 1 := fun t => c21158 h t h16 h15 h5 h12 h4 h13 _x14
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c21161 h t h18 h16 _x26 h8 h5 h12 _x24 _x21)
  have h20 : ¬ p false 1 6 := fun t => c332 h h4 h5 _x14 h1 t h19
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c21166 h t h21 h18 _x26 h7 h9 h10 h12 _x24 h13)
  have h23 : ¬ p true 3 6 := fun t => c523 h _x26 h18 h9 h12 t h22
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c21167 h t h21 h17 _x26 h7 h9 h10 h12 _x24 h13)
  have h25 : ¬ p true 1 2 := fun t => c431 h h2 h24 t h9 h7 h13
  have h26 : ¬ p true 2 6 := fun t => c401 h h24 h18 h9 h7 h13 t
  have h27 : ¬ p true 2 5 := fun t => c405 h h24 h18 h9 h12 h13 t
  have h28 : ¬ p true 2 4 := fun t => c445 h _x26 h24 t h9 h21 h13
  exact c17554 h h23 h3 h27 h25 h9 h21 h10 h13 h28 h24 h14 h26
theorem c21169 (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : ¬ p false 4 6 := fun t => c21134 h t _x24 _x21 _x14
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c21156 h t _x24 _x21 _x14)
  have h9 : ¬ p false 1 4 := fun t => c100 h h5 h8 _x14 h2 t h1
  have h10 : ¬ p false 4 5 := fun t => c18952 h h2 h1 t h8 h5
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : ¬ p true 0 5 := fun t => c21168 h t _x24 _x21 _x14
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c18922 h h2 h1 t h5 h14
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c21132 h h8 t h14 h5 _x21 _x14)
  have h17 : ¬ p false 3 6 := fun t => c18923 h h2 t h5 h14 h16
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c2371 h h11 h0 t h18 h12 h7 h4
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c18994 h h2 h1 h8 h20 t
  have h22 : ¬ p false 1 6 := fun t => c340 h h5 h8 h16 t h2 h20
  exact c20027 h h15 _x21 h17 h3 h22 h14 h8 h20 h21 h10
theorem c21170 (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p false 4 5 := fun t => c18933 h _x5 h0 _x2 _x8 t
  have h4 : ¬ p false 2 4 := fun t => c94 h _x5 _x2 t h0 _x8 h2
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c1830 h _x4 _x9 h4 h3 h1 _x11 t _x21)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c20027 h h4 _x21 t h1 _x11 _x5 _x2 _x17 _x4 h3)
  exact c342 h _x5 _x2 h5 h6 _x8 h2
theorem c21171 (_x22 : p true 0 1) (_x23 : p true 0 2) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 2 5 := fun t => c457 h _x25 _x23 t _x42 _x32 _x30
  have h3 : ¬ p true 1 2 := fun t => c431 h h0 _x23 t _x30 _x40 _x42
  have h4 : ¬ p true 1 3 := fun t => c551 h h0 _x24 t _x30 _x40 _x42
  have h5 : ¬ p true 3 6 := fun t => c521 h _x24 _x22 _x30 _x40 _x42 t
  have h6 : ¬ p true 2 4 := fun t => c429 h _x23 _x22 _x32 _x42 _x40 t
  have h7 : ¬ p true 2 6 := fun t => c401 h _x23 _x22 _x30 _x40 _x42 t
  exact c17554 h h5 h1 h2 h3 _x30 _x32 _x25 _x42 h6 _x23 h4 h7
theorem c21172 (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p true 1 3 := fun t => c551 h h0 h3 t _x30 _x40 h4
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c19000 h h1 _x5 t _x14 h6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h10 : ¬ p false 0 2 := fun t => c21170 h t _x11 _x9 h7 _x5 h6 _x17 _x21
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c21171 h t h11 h9 h8 _x30 _x40 h3 h4
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c18931 h h1 h13 _x17 t _x5
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c641 h h3 h11 h15 _x40 h4 t
  have h17 : ¬ p true 2 3 := fun t => c671 h h0 h3 t h15 _x40 h4
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : ¬ p false 2 6 := fun t => c282 h _x5 h13 h6 h18 t _x14
  have h21 : ¬ p false 4 5 := fun t => c18939 h h19 h1 _x5 t h13
  exact c1830 h h7 _x9 h14 h21 h2 _x11 h20 _x21
theorem c21173 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p false 0 4 := fun t => c19000 h h2 _x5 t _x14 _x8
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : ¬ p false 0 3 := fun t => c18888 h _x18 t _x14 _x5 _x11
  have h8 : ¬ p false 4 5 := fun t => c18957 h _x18 h2 _x11 t _x14
  have h9 : ¬ p false 2 4 := fun t => c852 h _x11 h0 _x14 t h2 _x18
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1029 h t _x2 h7 h1 _x9 h9 h8 _x20)
  have h11 : ¬ p true 2 6 := fun t => c14300 h _x18 _x14 _x11 h10 h5 _x5 h4 h6 t h2
  have h12 : ¬ p false 2 6 := fun t => c282 h _x5 h10 _x8 _x18 t _x14
  exact c15 h h12 h11
theorem c21174 (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c21172 h t _x9 _x5 _x30 _x17 _x40 _x21 _x14)
  have h3 : ¬ p false 4 6 := fun t => c19019 h t h1 h2 _x17 _x14
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 1 3 := fun t => c551 h h0 h4 t _x30 _x40 h5
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p false 3 6 := fun t => c21173 h t _x2 h3 h2 _x9 _x5 h7 _x21 _x14
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c641 h h4 h8 t _x40 h5 h10
  have h12 : ¬ p true 0 1 := fun t => c521 h h4 t _x30 _x40 h5 h10
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  exact c18931 h h1 h14 _x17 h13 _x5
theorem c21175 (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 1 3 := fun t => c551 h h0 h4 t _x30 _x40 h5
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c19000 h h1 _x5 t _x14 h7
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c21172 h t _x9 _x5 _x30 _x17 _x40 _x21 _x14)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c21174 h t _x9 _x5 _x30 _x17 _x40 _x21 _x14)
  have h11 : ¬ p false 4 5 := fun t => c18933 h _x5 h1 h10 h7 t
  have h12 : ¬ p false 2 4 := fun t => c94 h _x5 h10 t h1 h7 h2
  have h13 : ¬ p false 3 6 := fun t => c18937 h _x17 t h10 h9 _x5
  have h14 : ¬ p false 2 6 := fun t => c338 h _x5 h10 t h9 h7 _x17
  exact c1828 h h8 _x9 h12 h11 h3 h14 h13 _x21
theorem c21176 (_x36 : p true 2 6) (_x23 : p true 0 2) (_x9 : p false 1 4) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 1 3 := fun t => c551 h h0 h2 t _x30 _x40 h3
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c19000 h h1 _x5 t _x14 h5
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c401 h _x23 t _x30 _x40 h3 _x36
  have h9 : ¬ p true 2 3 := fun t => c681 h h7 h2 t _x36 h3 _x40
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  exact c50 h _x5 h10 _x9 h1 h11 _x14
theorem c21177 (_x5 : p false 0 5) (_x30 : p true 1 4) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p true 1 3 := fun t => c551 h h0 h3 t _x30 _x40 h4
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c19000 h h2 _x5 t _x14 h6
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c21175 h t _x5 _x30 _x17 _x40 _x21 _x14)
  have h9 : ¬ p false 0 2 := fun t => c18932 h _x17 h2 h8 t _x5
  have h10 : ¬ p false 0 3 := fun t => c19031 h h2 h8 _x5 t _x14
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h12 : ¬ p true 2 6 := fun t => c21176 h t h11 h8 _x5 _x30 _x40 _x21 _x14
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c19018 h h1 t h13 _x17 h2
  have h15 : ¬ p false 3 6 := fun t => c840 h h1 h8 h2 t h13 _x14
  have h16 : ¬ p false 1 6 := fun t => c838 h t h8 h2 _x17 _x14 h13
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1133 h t h9 h10 h7 h16 h15 h14 _x21)
  have h19 : ¬ p true 2 4 := fun t => c641 h h3 h11 t _x40 h4 h17
  have h20 : ¬ p false 2 4 := fun t => c18931 h h2 h18 _x17 t _x5
  exact c13 h h20 h19
theorem c21178 (_x15 : p false 2 6) (_x9 : p false 1 4) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 3 6 := fun t => c840 h h0 _x9 h1 t _x15 _x14
  have h3 : ¬ p false 1 6 := fun t => c838 h t _x9 h1 _x17 _x14 _x15
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  exact c579 h _x26 _x24 h4 h5 _x30 _x40
theorem c21179 (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p true 1 2 := fun t => c431 h h0 h6 t _x30 _x40 h5
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h9 : ¬ p false 0 5 := fun t => c21177 h t _x30 h8 _x40 _x21 _x14
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h13 : ¬ p true 0 1 := fun t => c401 h h6 t _x30 _x40 h5 h12
  have h14 : ¬ p true 1 6 := fun t => c459 h h10 h6 h12 t _x30 _x40
  have h15 : ¬ p true 2 3 := fun t => c679 h h10 h11 t h12 _x41 _x40
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c1247 h h13 h7 h2 h14 h15 h1 _x38 t)
  have h19 : ¬ p false 0 4 := fun t => c18995 h t h3 h8 _x14 h16
  have h20 : ¬ p false 4 6 := fun t => c19019 h t h3 h17 h8 _x14
  have h21 : ¬ p true 2 4 := fun t => c641 h h11 h6 t _x40 h5 h18
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h23 : ¬ p false 0 3 := fun t => c60 h t h16 h4 _x14 h22 h3
  have h24 : ¬ p false 3 6 := fun t => c852 h h17 h4 _x14 h22 h3 t
  exact c1112 h _x2 h23 h19 h9 _x15 h24 h20 _x21
theorem c21180 (_x11 : p false 1 6) (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p false 4 6 := fun t => c19018 h h0 t _x15 _x17 h1
  have h4 : ¬ p false 4 5 := fun t => c806 h _x11 _x8 h1 t _x14 _x15
  have h5 : ¬ p false 2 4 := fun t => c856 h _x11 h0 _x17 h1 t _x15
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c1014 h _x2 t _x5 h2 _x9 h5 h4 h3)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1024 h t _x2 _x5 h2 _x9 h5 h4 h3)
  exact c300 h h6 h7 _x11 _x15 _x14 _x17
theorem c21181 (_x2 : ¬ p false 0 2) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p false 0 5 := fun t => c21177 h t _x30 h2 _x40 _x21 _x14
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : ¬ p true 1 3 := fun t => c551 h h0 h5 t _x30 _x40 h6
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p true 1 2 := fun t => c431 h h0 h9 t _x30 _x40 h6
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c21179 h t _x2 _x30 _x38 _x41 _x40 _x21 _x14)
  have h12 : ¬ p false 1 4 := fun t => c21178 h h11 t h4 _x30 h2 _x40 h5 _x14
  have h13 : ¬ p false 1 6 := fun t => c21180 h t h12 h11 _x2 h3 h8 h2 _x14
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c455 h h0 h9 t _x40 _x30 h14
  have h16 : ¬ p true 3 6 := fun t => c579 h h4 h5 t h14 _x30 _x40
  have h17 : ¬ p true 2 6 := fun t => c459 h h4 h9 t h14 _x30 _x40
  have h18 : ¬ p true 2 4 := fun t => c445 h h4 h9 t _x30 h14 h6
  exact c1437 h h10 h18 h15 h17 h7 h1 _x38 h16
theorem c21182 (_x36 : ¬ p true 2 6) (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c17836 h t h0 _x32 _x39 _x25 h1 _x38 _x23 _x29 _x36 _x40)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c17898 h _x38 _x42 _x39 _x32 t h0 _x25 _x22 _x23 _x29 _x36)
  exact c14364 h _x32 h2 _x41 h3 _x25 _x26 _x24 h1 h0 _x29 h4
theorem c21183 (_x32 : p true 1 6) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : ¬ p false 0 4 := fun t => c18994 h h1 h0 _x2 h4 t
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c551 h h2 _x24 t _x30 _x40 _x42
  have h8 : ¬ p true 3 6 := fun t => c579 h _x26 _x24 t _x32 _x30 _x40
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c292 h _x2 t h1 h4 h9 _x15
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c21171 h h11 t _x32 h6 _x30 _x40 _x24 _x42
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c21182 h t h12 h11 h8 _x32 h6 _x26 h7 _x38 _x41 _x40 _x24 _x42)
  have h14 : ¬ p true 1 2 := fun t => c469 h _x26 h6 _x30 t h13 _x42
  have h15 : ¬ p true 2 4 := fun t => c397 h _x26 h11 _x30 t h13 _x42
  have h16 : ¬ p true 2 5 := fun t => c421 h h6 h11 _x32 h13 t _x40
  exact c17165 h h3 h7 _x30 h8 h16 h12 _x32 h15 h14 _x40 h2
theorem c21184 (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c21181 h t _x30 _x38 _x41 _x40 _x21 _x14)
  have h7 : ¬ p false 0 4 := fun t => c18994 h h3 h0 h6 h5 t
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p false 0 5 := fun t => c21177 h t _x30 h5 _x40 _x21 _x14
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : ¬ p true 1 3 := fun t => c551 h h2 h11 t _x30 _x40 h12
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c19018 h h3 t _x15 h5 h0
  have h16 : ¬ p true 1 6 := fun t => c21183 h t _x15 h6 h10 _x30 _x38 _x41 _x40 h11 h12
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c806 h h17 h14 h0 t _x14 _x15
  have h19 : ¬ p false 2 4 := fun t => c856 h h17 h3 h5 h0 t _x15
  have h20 : ¬ p false 0 3 := fun t => c340 h t h6 _x15 h17 h3 h5
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1019 h t h20 h9 h1 _x9 h19 h18 h15)
  have h23 : ¬ p true 2 3 := fun t => c671 h h2 h11 t h21 _x40 h12
  have h24 : ¬ p false 3 6 := fun t => c292 h h6 h22 h3 h5 t _x15
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  have h26 : ¬ p true 0 2 := fun t => c641 h h11 t h21 _x40 h12 h25
  have h27 : ¬ p true 0 1 := fun t => c521 h h11 t _x30 _x40 h12 h25
  have h28 : ¬ p true 2 6 := fun t => c699 h h10 h11 h25 t h21 _x40
  have h29 : ¬ p true 2 5 := fun t => c705 h h8 h11 h25 h12 t h21
  exact c1199 h h27 h13 h4 h16 h26 h23 h29 h28
theorem c21185 (_x9 : ¬ p false 1 4) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c21181 h t _x30 _x38 _x41 _x40 _x21 _x14)
  have h6 : ¬ p false 0 4 := fun t => c18994 h h1 h2 h5 h4 t
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p true 1 3 := fun t => c551 h h0 h7 t _x30 _x40 h8
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c21184 h t _x9 _x30 _x38 _x41 _x40 _x21 _x14
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c17382 h _x40 h5 h11 h3 h10 t)
  have h13 : ¬ p false 4 5 := fun t => c40 h h5 h12 h10 h2 t _x14
  have h14 : ¬ p false 2 4 := fun t => c64 h h5 h12 h1 h4 h2 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c1830 h h6 _x9 h14 h13 h3 t h11 _x21)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c1828 h h6 _x9 h14 h13 h3 h11 t _x21)
  exact c304 h h5 h12 h15 h16 h4 _x14
theorem c21186 (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 1 3 := fun t => c551 h h0 h4 t _x30 _x40 h5
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c21177 h t _x30 h3 _x40 _x21 _x14
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c21181 h t _x30 _x38 _x41 _x40 _x21 _x14)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c21185 h t _x30 _x38 _x41 _x40 _x21 _x14)
  have h12 : ¬ p false 0 1 := fun t => c52 h h10 t h11 h1 h3 _x14
  have h13 : ¬ p false 2 6 := fun t => c21178 h t h11 h9 _x30 h3 _x40 h4 _x14
  exact c17382 h _x40 h10 h13 h2 h7 h12
theorem c21187 (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : ¬ p false 0 5 := fun t => c18932 h _x17 h0 _x9 _x2 t
  have h3 : ¬ p false 1 3 := fun t => c17382 h _x40 _x2 _x15 h1 t _x1
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  exact c10284 h h4 h5
theorem c21188 (_x29 : p true 1 3) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x30 : ¬ p true 1 4) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : ¬ p true 2 3 := fun t => c681 h h2 _x24 t _x36 _x42 _x40
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 1 2 := fun t => c393 h h2 h4 t _x36 _x42 _x40
  have h6 : ¬ p true 3 6 := fun t => c513 h h2 h4 _x29 t _x42 _x40
  have h7 : ¬ p true 1 6 := fun t => c561 h h2 _x24 _x29 t _x42 _x40
  exact c1237 h h5 _x30 h0 h7 h3 h1 _x38 h6
theorem c21189 (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 1 4 := fun t => c21186 h t _x38 _x41 _x40 _x21 _x14
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p true 1 2 := fun t => c393 h h2 h3 t h9 h8 _x40
  have h11 : ¬ p false 0 2 := fun t => c21187 h t _x15 _x1 h5 h6 _x40
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c21188 h t h9 _x1 h4 _x38 _x40 h7 h8
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c17241 h t _x15 h0 h14 _x1
  have h16 : ¬ p false 2 4 := fun t => c17342 h t _x21 h11 _x40 _x14 h15 _x15 h14 _x1
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c429 h h12 h3 t h8 _x40 h17
  exact c17343 h h7 h18 h17 h4 h10 h8 h1 h12 _x40 _x41 h9 h2
theorem c21190 (_x1 : ¬ p false 0 1) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 4 := fun t => c21186 h t _x38 _x41 _x40 _x21 _x14
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c21189 h t _x1 _x38 _x41 _x40 _x21 _x14)
  have h9 : ¬ p false 4 6 := fun t => c19018 h h1 t h8 h4 h0
  have h10 : ¬ p false 3 6 := fun t => c840 h h1 h3 h0 t h8 _x14
  have h11 : ¬ p false 1 6 := fun t => c838 h t h3 h0 h4 _x14 h8
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : ¬ p true 1 3 := fun t => c513 h h7 h6 t h12 h5 _x40
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c17144 h t h14 _x1
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c19102 h h0 h10 h15 t h11 _x14 h9 h3 _x21 _x1)
  have h17 : ¬ p false 0 5 := fun t => c18932 h h4 h0 h3 h16 t
  have h18 : ¬ p false 0 3 := fun t => c100 h t h16 _x14 h1 h3 h0
  exact c1118 h _x1 h18 h15 h17 h11 h10 h9 _x21
theorem c21191 (_x15 : p false 2 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 2 := fun t => c52 h t _x1 _x9 h1 _x17 _x14
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 0 4 := fun t => c18995 h t h1 _x17 _x14 _x1
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : ¬ p false 4 6 := fun t => c19018 h h0 t _x15 _x17 h1
  have h8 : ¬ p false 3 6 := fun t => c840 h h0 _x9 h1 t _x15 _x14
  have h9 : ¬ p false 1 6 := fun t => c838 h t _x9 h1 _x17 _x14 _x15
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : ¬ p true 2 4 := fun t => c641 h h5 h3 t _x40 h6 h10
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c60 h t _x1 h0 _x14 h12 h1
  have h14 : ¬ p false 0 5 := fun t => c18931 h h1 _x1 _x17 h12 t
  exact c1113 h h2 h13 h4 h14 h9 h8 h7 _x21
theorem c21192 (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 0 3 := fun t => c60 h t _x1 h1 _x14 _x13 h0
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c1114 h _x2 h2 _x4 _x5 t _x15 _x20 _x21)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c1112 h _x2 h2 _x4 _x5 _x15 t _x20 _x21)
  exact c852 h h3 h1 _x14 _x13 h0 h4
theorem c21193 (_x22 : p true 0 1) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 2 := fun t => c393 h _x25 _x22 t _x36 _x42 _x40
  have h2 : ¬ p true 1 6 := fun t => c429 h _x23 _x22 t _x42 _x40 _x34
  exact c17343 h _x24 h2 _x34 _x30 h1 _x42 h0 _x23 _x40 _x41 _x36 _x25
theorem c21194 (_x20 : ¬ p false 4 6) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 1 4 := fun t => c21186 h t _x38 _x41 _x40 _x21 _x14
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c21190 h t _x38 _x41 _x40 _x21 _x14)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : ¬ p false 0 4 := fun t => c18995 h t h0 h7 _x14 h5
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h11 : ¬ p false 2 6 := fun t => c21191 h t h5 h4 h7 _x40 _x21 _x14
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c681 h h9 h10 t h12 h6 _x40
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c50 h t h5 h4 h0 h14 _x14
  have h16 : ¬ p false 0 2 := fun t => c52 h t h5 h4 h0 h7 _x14
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p false 2 4 := fun t => c21192 h t _x20 h15 h11 h16 h8 h5 _x21 _x14
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c641 h h10 h17 h19 _x40 h6 t
  have h21 : ¬ p true 0 1 := fun t => c21193 h t h19 h12 h17 h9 h3 _x41 _x40 h10 h6
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c14267 h h10 h21 _x20 h2 t h19 h8 h3 h15 h9 _x21 h11 h1)
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c1257 h h21 t h3 h2 h13 h1 _x38 h20)
  exact c441 h h9 h17 h23 h22 h6 _x40
theorem c21195 (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : ¬ p true 1 4 := fun t => c21186 h t _x38 _x41 _x40 _x21 _x14
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c21190 h t _x38 _x41 _x40 _x21 _x14)
  have h8 : ¬ p false 0 4 := fun t => c18995 h t h1 h4 _x14 h7
  have h9 : ¬ p false 0 2 := fun t => c52 h t h7 h6 h1 h4 _x14
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h12 : ¬ p false 2 6 := fun t => c21191 h t h7 h6 h4 _x40 _x21 _x14
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c681 h h10 h2 t h13 h3 _x40
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c50 h t h7 h6 h1 h15 _x14
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c21194 h t _x38 _x41 _x40 _x21 _x14)
  have h18 : ¬ p false 1 6 := fun t => c19019 h h17 h1 t h4 _x14
  have h19 : ¬ p false 3 6 := fun t => c19020 h h17 t h6 h4 _x14
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c1115 h h9 t h8 h16 h18 h12 h19 _x21)
  have h22 : ¬ p true 2 4 := fun t => c641 h h2 h11 t _x40 h3 h20
  have h23 : ¬ p false 2 4 := fun t => c60 h h21 h7 h0 _x14 t h1
  exact c13 h h23 h22
theorem c21196 (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 2 3 := fun t => c725 h h0 _x25 _x40 _x38 t _x36
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c693 h _x25 _x24 _x38 t _x36 _x41
  have h7 : ¬ p true 0 2 := fun t => c665 h _x24 t _x36 _x41 _x40 _x38
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c695 h h0 _x24 _x38 _x40 t _x36
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h11 : ¬ p false 0 5 := fun t => c86 h t h8 h5 h1 h10 h2
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c10284 h h12 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c1191 h h13 _x30 h3 t h7 h4 h9 h6)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1211 h t h13 _x30 h3 h7 h4 h9 h6)
  exact c545 h _x24 h15 h14 _x41 _x40 _x38
theorem c21197 (_x25 : p true 0 4) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 2 4 := fun t => c695 h h0 _x24 _x38 _x40 t _x36
  have h3 : ¬ p true 0 2 := fun t => c665 h _x24 t _x36 _x41 _x40 _x38
  have h4 : ¬ p true 2 3 := fun t => c725 h h0 _x25 _x40 _x38 t _x36
  have h5 : ¬ p true 2 5 := fun t => c693 h _x25 _x24 _x38 t _x36 _x41
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c21196 h t _x25 _x36 _x38 _x41 _x40 _x24)
  have h7 : ¬ p true 1 6 := fun t => c575 h h0 _x24 _x38 _x40 h6 t
  have h8 : ¬ p true 0 1 := fun t => c525 h _x24 t h6 _x41 _x42 _x38
  have h9 : ¬ p true 1 3 := fun t => c551 h h0 _x24 t h6 _x40 _x42
  exact c1201 h h8 h9 h1 h7 h3 h4 h2 h5
theorem c21198 (_x36 : p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c21195 h t _x41 _x40 _x21 _x14)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 0 2 := fun t => c665 h h4 t _x36 _x41 _x40 h3
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 0 4 := fun t => c21197 h t _x36 h3 _x41 _x40 h4 h5
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c18994 h h1 h0 h7 t h9
  have h11 : ¬ p false 1 3 := fun t => c98 h h9 h7 _x14 h1 t h0
  have h12 : ¬ p true 1 3 := fun t => c6727 h h10 h2 t
  exact c8 h h11 h12
theorem c21199 (_x2 : p false 0 2) (_x4 : p false 0 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p false 3 5 := fun t => c18994 h h1 h0 _x2 t _x4
  have h4 : ¬ p false 1 3 := fun t => c98 h _x4 _x2 _x14 h1 t h0
  have h5 : ¬ p true 1 3 := fun t => c6727 h h3 h2 t
  exact c8 h h4 h5
theorem c21200 (_x4 : p false 0 4) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p false 0 2 := fun t => c21199 h t _x4 _x14
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 2 3 := fun t => c627 h h0 h4 t _x38 _x40 _x41
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c5792 h h6 t _x38 h4
  have h8 : ¬ p false 0 1 := fun t => c58 h _x4 t h2 _x14 h6 h1
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  exact c17144 h _x4 h9 h8
theorem c21201 (_x22 : p true 0 1) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c21195 h t _x41 _x40 _x21 _x14)
  have h5 : ¬ p true 2 3 := fun t => c627 h h0 _x23 t h4 _x40 _x41
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c5792 h h6 t h4 _x23
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : ¬ p true 2 4 := fun t => c645 h h8 _x23 t _x41 h9 h4
  have h11 : ¬ p true 2 6 := fun t => c21198 h t _x41 _x40 _x21 _x14
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p true 1 4 := fun t => c525 h h8 _x22 t _x41 h9 h4
  have h14 : ¬ p true 1 6 := fun t => c545 h h8 _x22 t _x41 _x40 h4
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c1187 h h7 h13 h1 h14 h5 h10 t h11)
  have h17 : ¬ p false 3 6 := fun t => c840 h h3 h15 h2 t h12 _x14
  have h18 : ¬ p true 3 6 := fun t => c653 h h8 _x23 h16 _x40 _x41 t
  exact c18 h h17 h18
theorem c21202 (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c1207 h _x22 _x29 _x30 h0 _x33 _x34 t _x36)
  have h6 : ¬ p false 3 6 := fun t => c840 h h2 h4 h1 t h3 _x14
  have h7 : ¬ p true 3 6 := fun t => c653 h _x24 _x23 h5 _x40 _x41 t
  exact c18 h h6 h7
theorem c21203 (_x23 : p true 0 2) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p true 2 6 := fun t => c21198 h t _x41 _x40 _x21 _x14
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c21195 h t _x41 _x40 _x21 _x14)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : ¬ p true 2 3 := fun t => c627 h h0 _x23 t h4 _x40 _x41
  have h8 : ¬ p true 2 4 := fun t => c645 h h5 _x23 t _x41 h6 h4
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : ¬ p true 1 3 := fun t => c5792 h h9 t h4 _x23
  have h12 : ¬ p true 0 1 := fun t => c21201 h t _x23 _x41 _x40 _x21 _x14
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c21202 h t h12 h11 h8 h7 _x23 h3 _x41 _x40 h5 _x14)
  have h14 : ¬ p true 1 6 := fun t => c575 h h0 h5 h4 _x40 h13 t
  have h15 : ¬ p true 3 6 := fun t => c2371 h h13 h0 h4 t _x40 _x41 h6
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  exact c852 h h16 h2 _x14 h10 h1 h17
theorem c21204 (_x34 : ¬ p true 2 4) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19786 h _x23 _x24 _x41 _x29 h0 _x38 _x34 _x40 _x36 t)
  have h3 : ¬ p true 1 6 := fun t => c575 h h0 _x24 _x38 _x40 h2 t
  have h4 : ¬ p true 0 1 := fun t => c525 h _x24 t h2 _x41 _x42 _x38
  exact c1200 h h4 _x29 h1 h3 _x23 _x33 _x34 _x36
theorem c21205 (_x30 : p true 1 4) (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 1 6 := fun t => c575 h h1 _x24 _x38 _x40 _x30 t
  have h3 : ¬ p true 0 1 := fun t => c525 h _x24 t _x30 _x41 _x42 _x38
  exact c13812 h _x38 _x33 _x42 h0 _x41 _x24 h3 _x25 _x34 h2 h1 _x29
theorem c21206 (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c21204 h t _x33 _x29 _x23 _x36 _x38 _x41 _x40 _x24 _x42)
  have h3 : ¬ p true 2 5 := fun t => c691 h h0 _x24 _x38 t h2 _x41
  have h4 : ¬ p true 1 4 := fun t => c21205 h t h2 _x33 _x29 _x25 _x38 _x41 _x40 _x24 _x42
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1209 h t _x29 h4 h1 _x23 _x33 h3 _x36)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c1189 h _x29 h4 h1 t _x23 _x33 h3 _x36)
  exact c545 h _x24 h5 h6 _x41 _x40 _x38
theorem c21207 (_x29 : ¬ p true 1 3) (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c21206 h t _x29 _x23 _x25 _x36 _x38 _x41 _x40 _x24 _x42)
  have h3 : ¬ p true 2 5 := fun t => c677 h _x25 _x24 h2 t _x42 _x41
  have h4 : ¬ p true 2 4 := fun t => c671 h h1 _x24 h2 t _x40 _x42
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19786 h _x23 _x24 _x41 _x29 h1 _x38 h4 _x40 _x36 t)
  have h6 : ¬ p true 1 6 := fun t => c575 h h1 _x24 _x38 _x40 h5 t
  have h7 : ¬ p true 0 1 := fun t => c525 h _x24 t h5 _x41 _x42 _x38
  exact c1198 h h7 _x29 h0 h6 _x23 h4 h3 _x36
theorem c21208 (_x41 : p true 4 6) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c21195 h t _x41 _x40 _x21 _x14)
  have h6 : ¬ p true 2 6 := fun t => c21198 h t _x41 _x40 _x21 _x14
  have h7 : ¬ p false 0 4 := fun t => c21200 h t h5 _x41 _x40 _x14
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c21203 h t _x41 _x40 _x21 _x14
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c21207 h t h9 h4 h8 h6 h5 _x41 _x40 h3)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h11
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 h11)
  have h14 : ¬ p true 1 4 := fun t => c551 h h1 h3 h11 t _x40 h4
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  exact c18932 h h13 h2 h16 h10 h15
theorem c21209 (_x29 : p true 1 3) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 4 6 := fun t => c21208 h t _x40 _x21 _x14
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h7 : ¬ p true 1 6 := fun t => c561 h _x25 h4 _x29 t h5 _x40
  have h8 : ¬ p false 1 6 := fun t => c19019 h h3 h1 t h6 _x14
  exact c11 h h8 h7
theorem c21210 (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p false 0 4 := fun t => c21199 h _x2 t _x14
  have h4 : ¬ p false 2 4 := fun t => c64 h _x2 _x1 h0 _x17 h1 t
  have h5 : ¬ p false 1 4 := fun t => c52 h _x2 _x1 t h1 _x17 _x14
  exact c1830 h h3 h5 h4 _x19 h2 _x11 _x15 _x21
theorem c21211 (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : ¬ p true 4 6 := fun t => c21208 h t _x40 _x21 _x14
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : ¬ p false 0 4 := fun t => c21199 h h9 t _x14
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c21209 h t h11 _x40 _x21 _x14
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c808 h h2 h13 h1 h6 t _x14
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c17382 h _x40 h9 h14 h0 h13 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h17 : ¬ p false 4 5 := fun t => c40 h h9 h15 h13 h1 t _x14
  have h18 : ¬ p true 2 3 := fun t => c681 h h11 h7 t h16 h8 _x40
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c850 h t h2 _x14 h19 h1 h6
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p false 3 5 := fun t => c21210 h t h20 h17 h15 h14 h9 _x21 _x14
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h22 t)
  have h24 : ¬ p false 3 6 := fun t => c16814 h h6 t h7 h16 h13 h23 h3 h2 _x14
  have h25 : ¬ p true 2 4 := fun t => c695 h h3 h7 h23 _x40 t h16
  have h26 : ¬ p true 1 4 := fun t => c577 h h11 h7 h23 h8 h21 t
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  have h28 : ¬ p true 0 1 := fun t => c541 h h11 t h21 h27 h23 _x40
  have h29 : ¬ p true 2 5 := fun t => c701 h h11 h7 h27 h16 t _x40
  exact c1211 h h28 h12 h26 h4 _x23 h18 h25 h29
theorem c21212 (_x38 : p true 3 5) (_x8 : p false 1 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p false 2 6 := fun t => c808 h h2 _x8 h0 _x20 t _x14
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p false 3 6 := fun t => c16814 h _x20 t _x24 h4 _x8 _x38 h1 h2 _x14
  have h6 : ¬ p true 3 6 := fun t => c661 h _x25 _x23 h4 t _x38 _x40
  exact c18 h h5 h6
theorem c21213 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p false 2 6 := fun t => c808 h h1 _x8 h0 _x20 t _x14
  have h4 : ¬ p false 2 4 := fun t => c19014 h h1 _x20 _x18 t _x17
  have h5 : ¬ p false 1 4 := fun t => c19020 h _x20 _x18 t _x17 _x14
  have h6 : ¬ p false 4 5 := fun t => c18956 h _x20 _x18 _x8 t _x14
  exact c1830 h _x4 h5 h4 h6 h2 _x11 h3 _x21
theorem c21214 (_x4 : ¬ p false 0 4) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c21211 h t _x40 _x21 _x14)
  have h4 : ¬ p true 4 6 := fun t => c21208 h t _x40 _x21 _x14
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : ¬ p true 1 3 := fun t => c21209 h t h8 _x40 _x21 _x14
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c808 h h1 h10 h2 h5 t _x14
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c17241 h h5 h11 h0 h10 t)
  have h14 : ¬ p true 2 3 := fun t => c681 h h8 h6 t h12 h7 _x40
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c850 h t h1 _x14 h15 h2 h5
  have h17 : ¬ p true 3 5 := fun t => c21212 h t h10 h8 h3 h5 _x40 h6 _x14
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c21213 h t h18 h16 h10 _x4 h5 _x21 _x14
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 2 4 := fun t => c641 h h6 h3 t _x40 h7 h20
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h23 : ¬ p false 0 2 := fun t => c64 h t h13 h1 h18 h2 h22
  have h24 : ¬ p false 0 3 := fun t => c60 h t h13 h1 _x14 h22 h2
  have h25 : ¬ p false 0 5 := fun t => c38 h t h13 h10 h2 h22 _x14
  exact c1115 h h23 h24 _x4 h25 h16 h11 h19 _x21
theorem c21215 (_x17 : p false 3 5) (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c21214 h t _x40 _x21 _x14)
  have h4 : ¬ p true 4 6 := fun t => c21208 h t _x40 _x21 _x14
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c19018 h h0 h5 t _x17 h1
  have h7 : ¬ p false 0 1 := fun t => c18995 h h3 h1 _x17 _x14 t
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c17241 h h5 h6 h2 t h7
  have h10 : ¬ p true 1 3 := fun t => c21209 h t h8 _x40 _x21 _x14
  exact c8 h h9 h10
theorem c21216 (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 1 2 := fun t => c321 h _x24 _x23 t _x32 _x42 _x38
  have h3 : ¬ p true 0 1 := fun t => c299 h _x26 t _x32 _x36 _x33 _x38
  exact c1310 h h3 h2 _x29 h1 _x25 _x34 h0 _x41
theorem c21217 (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 4 6 := fun t => c21208 h t _x40 _x21 _x14
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c21211 h t _x40 _x21 _x14)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c21214 h t _x40 _x21 _x14)
  have h12 : ¬ p false 3 5 := fun t => c21215 h t _x40 _x21 _x14
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 1 3 := fun t => c6727 h h12 h0 t
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h11 h15 t)
  have h17 : ¬ p false 0 5 := fun t => c19000 h h1 t h11 _x14 h15
  have h18 : ¬ p false 2 6 := fun t => c808 h h2 h15 h1 h9 t _x14
  have h19 : ¬ p true 0 4 := fun t => c21212 h h13 h15 t h10 h9 _x40 h6 _x14
  have h20 : ¬ p false 2 3 := fun t => c58 h h11 h16 h2 _x14 t h1
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h24 : ¬ p true 2 4 := fun t => c695 h h3 h6 h13 _x40 t h22
  have h25 : ¬ p false 3 6 := fun t => c16831 h h22 h10 _x40 t h6 h15 h13 h3 h2 _x14
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h27 : ¬ p true 1 6 := fun t => c21216 h t h24 h23 h22 h21 h19 h14 h13 h10 h8 h6 h7
  have h28 : p true 0 1 := Classical.byContradiction (fun t => c1295 h t h14 h5 h27 h19 h24 h4 h8)
  have h29 : p true 1 2 := Classical.byContradiction (fun t => c16319 h _x40 h10 h27 h5 h21 h7 h26 h23 h6 t h14 h22 h19)
  exact c273 h h6 h28 h29 h22 h7 h13
theorem c21218 (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 0 1 := fun t => c19709 h t _x24 _x25 _x42 _x33 _x41 _x40 _x26 _x38 _x23 _x29 _x36 _x39
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c1308 h h3 t _x29 h1 _x25 h2 _x40 _x41)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c1293 h h3 _x29 h1 t _x25 h2 _x40 _x41)
  exact c381 h h0 _x26 _x38 _x33 h4 h5
theorem c21219 (_x25 : ¬ p true 0 4) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p true 1 3 := fun t => c6727 h _x17 h1 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c808 h h0 h4 h2 _x20 t _x14
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c17241 h _x20 h7 h1 h4 t)
  have h9 : ¬ p false 0 2 := fun t => c40 h t h8 h4 h2 h6 _x14
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h12 : ¬ p false 3 6 := fun t => c18956 h _x20 t h4 h6 _x14
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h18 : ¬ p false 2 3 := fun t => c18831 h _x25 _x14 t h4 h6
  have h19 : ¬ p false 0 5 := fun t => c19000 h h2 t h17 _x14 h4
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c21013 h h15 h5 _x25 h20 h11 h16 t h10 h14 h3)
  have h23 : ¬ p true 4 6 := fun t => c645 h h15 h10 h22 t h16 h14
  exact c21218 h h23 _x25 h16 h13 h10 h11 h20 h21 h15 h5 h3 h14
theorem c21220 (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 1 2 := fun t => c321 h _x24 _x23 t _x32 _x42 h4
  have h6 : ¬ p true 0 1 := fun t => c299 h _x26 t _x32 _x36 _x33 h4
  exact c1307 h h6 h5 h3 h2 _x34 h1 _x40 _x41
theorem c21221 (_x33 : p true 2 3) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 2 4 := fun t => c697 h _x25 _x24 h3 _x42 _x36 t
  have h5 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h6 : ¬ p true 4 6 := fun t => c629 h _x25 _x23 _x33 h3 _x42 t
  have h7 : ¬ p true 1 6 := fun t => c21220 h t h6 _x33 _x26 h4 _x23 _x36 _x17 _x40 _x24 _x42
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1292 h t h5 h2 h7 h4 h1 _x40 h6)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c1287 h t h5 h2 h7 h4 h1 _x40 h6)
  exact c273 h _x24 h8 h9 _x36 _x42 h3
theorem c21222 (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : ¬ p false 2 6 := fun t => c808 h h2 h4 h1 _x20 t _x14
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c17241 h _x20 h10 h0 h4 t)
  have h13 : ¬ p false 0 3 := fun t => c18898 h h12 h1 t _x14 h7
  have h14 : ¬ p false 0 2 := fun t => c40 h t h12 h4 h1 h7 _x14
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c21219 h t _x20 _x17 _x21 _x14)
  have h17 : ¬ p true 2 4 := fun t => c697 h h16 h8 h5 h9 h11 t
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c38 h t h12 h4 h1 h18 _x14
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c21221 h t h20 h16 h15 h11 _x17 h6 h8 h9
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : ¬ p false 0 4 := fun t => c58 h t h12 h2 _x14 h22 h1
  have h24 : ¬ p false 1 6 := fun t => c850 h t h2 _x14 h22 h1 _x20
  exact c19101 h h2 h24 h19 h13 h14 h10 _x21 h22 h23 h7
theorem c21223 (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c21222 h t _x17 _x21 _x14
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p false 0 1 := fun t => c21192 h _x13 h1 _x5 _x15 _x2 _x4 t _x21 _x14
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c17341 h _x5 _x13 t _x21 h0 _x2 _x14 h1 _x15 _x4 h6
  have h9 : ¬ p true 1 4 := fun t => c525 h h4 h7 t h2 h5 h3
  exact c9 h h8 h9
theorem c21224 (_x4 : p false 0 4) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  exact c58 h _x4 h2 h1 _x14 _x12 h0
theorem c21225 (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p false 4 6 := fun t => c21222 h t _x17 _x21 _x14
  have h4 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c14249 h t h7 _x14 h3 _x13 _x4 _x5 _x21 h1 _x15 h2 h5
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c21223 h _x4 t _x15 _x5 _x13 _x17 _x21 _x14)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c17298 h h1 _x13 h2 t _x21 h9 _x14 h3 _x15 h5 h8)
  exact c18952 h h1 h2 h7 h9 h10
theorem c21226 (_x2 : p false 0 2) (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 1 6 := fun t => c806 h t _x8 h0 _x19 _x14 _x15
  have h3 : ¬ p false 0 1 := fun t => c40 h _x2 t _x8 h0 _x19 _x14
  have h4 : ¬ p false 0 3 := fun t => c18952 h h1 h0 _x19 _x2 t
  exact c12252 h _x13 h2 _x19 _x4 h0 _x5 h4 _x15 h1 h3 _x20 _x8
theorem c21227 (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p false 4 6 := fun t => c21222 h t _x17 _x21 _x14
  have h4 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c21225 h t _x5 _x4 _x13 _x17 _x21 _x14)
  have h9 : ¬ p false 3 6 := fun t => c18953 h h1 t h2 h8 h7
  have h10 : ¬ p false 1 6 := fun t => c806 h t h5 h2 h7 _x14 h8
  have h11 : ¬ p false 0 2 := fun t => c21226 h t h8 _x5 _x4 _x13 h3 h5 h7 _x14
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1123 h t h11 _x4 _x5 h10 h9 h3 _x21)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c1113 h h11 t _x4 _x5 h10 h9 h3 _x21)
  exact c18898 h h12 h2 h13 _x14 h7
theorem c21228 (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p false 4 6 := fun t => c21222 h t _x17 _x21 _x14
  have h4 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c18953 h h1 t h2 _x15 h7
  have h9 : ¬ p false 1 6 := fun t => c806 h t h5 h2 h7 _x14 _x15
  exact c1133 h _x1 _x2 _x3 _x4 h9 h8 h3 _x21
theorem c21229 (_x23 : p true 0 2) (_x25 : p true 0 4) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p false 4 6 := fun t => c21222 h t _x17 _x21 _x14
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : ¬ p true 2 4 := fun t => c645 h h10 _x23 t h4 h11 h7
  have h13 : ¬ p true 2 3 := fun t => c629 h _x25 _x23 t h7 h11 h4
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : ¬ p false 0 4 := fun t => c21224 h t h15 h6 _x14
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c21227 h t h16 h14 _x17 _x21 _x14)
  have h18 : ¬ p false 0 1 := fun t => c18939 h h15 h2 h17 h9 t
  have h19 : ¬ p false 0 2 := fun t => c18933 h h17 h2 t h6 h9
  have h20 : ¬ p false 0 3 := fun t => c18922 h h1 h2 h14 t h17
  have h21 : ¬ p false 2 6 := fun t => c21228 h t h20 h19 h18 h16 _x17 _x21 _x14
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1134 h h18 h19 h20 h16 t h21 h3 _x21)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c1132 h h18 h19 h20 h16 h21 t h3 _x21)
  exact c18957 h h23 h2 h22 h9 _x14
theorem c21230 (_x25 : p true 0 4) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p false 4 6 := fun t => c21222 h t _x17 _x21 _x14
  have h4 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : ¬ p true 0 2 := fun t => c21229 h t _x25 _x17 _x21 _x14
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c21199 h h12 t _x14
  have h14 : ¬ p false 0 1 := fun t => c40 h h12 t h5 h2 h8 _x14
  have h15 : ¬ p false 0 3 := fun t => c18952 h h1 h2 h8 h12 t
  have h16 : ¬ p false 0 5 := fun t => c18933 h t h2 h12 h5 h8
  have h17 : ¬ p false 2 4 := fun t => c21227 h h16 h13 t _x17 _x21 _x14
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c697 h _x25 h9 h6 h10 t h18
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c18953 h h1 t h2 h20 h8
  have h22 : ¬ p false 1 6 := fun t => c806 h t h5 h2 h8 _x14 h20
  exact c1118 h h14 h15 h13 h16 h22 h21 h3 _x21
theorem c21231 (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 1 3 := fun t => c6727 h _x17 h0 t
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c21222 h t _x17 _x21 _x14
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c21230 h t _x17 _x21 _x14
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c18831 h h14 _x14 t h11 h6
  have h17 : ¬ p false 0 2 := fun t => c21199 h t h15 _x14
  have h18 : ¬ p false 0 5 := fun t => c19000 h h2 t h15 _x14 h11
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h22 : ¬ p true 2 4 := fun t => c735 h h1 h21 h9 h19 t h13
  have h23 : ¬ p true 2 6 := fun t => c21013 h h7 h5 h14 h19 t h8 h22 h20 h9 h10
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h25 : ¬ p false 1 6 := fun t => c806 h t h11 h2 h6 _x14 h24
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h25 t)
  have h27 : ¬ p true 1 2 := fun t => c321 h h7 h20 t h26 h8 h9
  have h28 : ¬ p true 0 1 := fun t => c309 h h20 t h26 h8 h9 h19
  exact c1311 h h28 h27 h10 h4 h14 h22 h3 h5
theorem c21232 (_x4 : p false 0 4) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  exact c18995 h _x4 h0 _x17 _x14 h1
theorem c21233 (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 1 3 := fun t => c10284 h h2 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c806 h t h4 h1 h6 _x14 _x15
  have h8 : ¬ p false 3 6 := fun t => c18953 h h0 t h1 _x15 h6
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h10 : ¬ p false 4 6 := fun t => c19018 h h0 t _x15 h9 h1
  have h11 : ¬ p false 0 4 := fun t => c21232 h t h4 h9 _x14
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c1113 h _x2 t h11 _x5 h7 h8 h10 _x21)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1123 h t _x2 h11 _x5 h7 h8 h10 _x21)
  exact c18898 h h13 h1 h12 _x14 h6
theorem c21234 (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 1 3 := fun t => c10284 h h3 t
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c21232 h t h5 h2 _x14
  have h7 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c19018 h h0 t _x15 h2 h1
  have h10 : ¬ p false 3 6 := fun t => c18953 h h0 t h1 _x15 h8
  have h11 : ¬ p false 1 6 := fun t => c806 h t h5 h1 h8 _x14 _x15
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c21233 h t _x15 _x5 _x21 _x14)
  have h13 : ¬ p false 0 1 := fun t => c40 h h12 t h5 h1 h8 _x14
  have h14 : ¬ p false 0 3 := fun t => c18952 h h0 h1 h8 h12 t
  exact c1118 h h13 h14 h6 _x5 h11 h10 h9 _x21
theorem c21235 (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 1 3 := fun t => c10284 h h2 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 2 6 := fun t => c21234 h t _x5 _x21 _x14
  have h6 : ¬ p false 4 6 := fun t => c17241 h t h5 h0 h4 _x1
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h8 : ¬ p false 0 4 := fun t => c21232 h t h4 h7 _x14
  have h9 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c1119 h _x1 _x3 h8 _x5 t h5 h6 _x21)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c1117 h _x1 _x3 h8 _x5 h5 t h6 _x21)
  exact c18957 h h12 h1 h11 h10 _x14
theorem c21236 (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p false 2 6 := fun t => c21234 h t _x5 _x21 _x14
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 1 3 := fun t => c10284 h h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c21232 h t h7 h4 _x14
  have h9 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c17241 h t h3 h0 h7 _x1
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c21235 h t _x1 _x5 _x21 _x14)
  have h13 : ¬ p false 0 2 := fun t => c18952 h h1 h2 h10 t h12
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1124 h _x1 h13 h8 _x5 t h3 h11 _x21)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c1122 h _x1 h13 h8 _x5 h3 t h11 _x21)
  exact c18957 h h15 h2 h14 h10 _x14
theorem c21237 (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c21236 h t _x5 _x21 _x14)
  have h7 : ¬ p false 0 2 := fun t => c40 h t h6 h3 h0 h5 _x14
  have h8 : ¬ p false 0 3 := fun t => c18898 h h6 h0 t _x14 h5
  have h9 : ¬ p false 2 6 := fun t => c21234 h t _x5 _x21 _x14
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h11 : ¬ p false 0 4 := fun t => c21232 h t h3 h10 _x14
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c1112 h h7 h8 h11 _x5 h9 t _x20 _x21)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c1114 h h7 h8 h11 _x5 t h9 _x20 _x21)
  exact c18957 h h12 h0 h13 h5 _x14
theorem c21238 (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h2 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c21232 h t h6 h1 _x14
  have h8 : ¬ p false 2 6 := fun t => c21234 h t _x5 _x21 _x14
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c21236 h t _x5 _x21 _x14)
  have h10 : ¬ p false 0 3 := fun t => c18898 h h9 h0 t _x14 h3
  have h11 : ¬ p false 0 2 := fun t => c40 h t h9 h6 h0 h3 _x14
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c21237 h t _x5 _x21 _x14)
  have h13 : ¬ p false 3 6 := fun t => c18956 h h12 t h6 h3 _x14
  have h14 : ¬ p false 1 6 := fun t => c19019 h h12 h0 t h1 _x14
  exact c1115 h h11 h10 h7 _x5 h14 h8 h13 _x21
theorem c21239 (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x21 : ¬ p false 5 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1135 h t _x2 _x3 _x4 _x11 _x15 _x18 _x21)
  have h10 : ¬ p false 2 3 := fun t => c18939 h t h0 _x5 h6 h9
  have h11 : ¬ p false 2 4 := fun t => c18931 h h0 h9 _x17 t _x5
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : ¬ p true 1 4 := fun t => c209 h h5 h3 h12 h8 h2 t
  have h15 : ¬ p true 1 3 := fun t => c233 h h5 _x24 t h2 h4 h13
  have h16 : ¬ p true 2 5 := fun t => c705 h h5 _x24 h8 h7 t h13
  have h17 : ¬ p true 3 5 := fun t => c707 h h1 h5 h13 h12 t h7
  have h18 : ¬ p true 0 5 := fun t => c709 h t h5 h13 h12 h8 h7
  have h19 : ¬ p true 0 1 := fun t => c183 h h5 t h2 h8 h12 h13
  have h20 : ¬ p true 1 2 := fun t => c247 h h5 _x24 h8 h2 t h13
  exact c1361 h h19 h20 h15 h14 h18 h16 h17 _x40
theorem c21240 (_x18 : p false 3 6) (_x20 : p false 4 6) (_x23 : p true 0 2) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h3 : ¬ p false 1 6 := fun t => c19019 h _x20 h0 t h2 _x14
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c21238 h t _x21 _x14)
  have h5 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c19014 h h1 _x20 _x18 t h2
  have h8 : ¬ p false 1 4 := fun t => c19020 h _x20 _x18 t h2 _x14
  have h9 : ¬ p false 1 3 := fun t => c18956 h _x20 _x18 t h6 _x14
  have h10 : ¬ p true 1 3 := fun t => c21133 h t _x23 _x15 h8 h3 h7 h4 _x20 _x21
  exact c8 h h9 h10
theorem c21241 (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c21238 h t _x21 _x14)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h6 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h9 : ¬ p false 1 6 := fun t => c19019 h _x20 h1 t h5 _x14
  have h10 : ¬ p false 3 6 := fun t => c21240 h t _x20 h3 _x15 _x21 _x14
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c21239 h h10 t h9 _x2 _x15 _x4 h4 h5 h6 h8 _x21)
  have h12 : ¬ p false 2 4 := fun t => c18922 h h0 h1 t h11 h4
  have h13 : ¬ p false 0 1 := fun t => c18898 h t h1 h11 _x14 h7
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  exact c17232 h h9 h14 _x21 h10 h7 _x2 _x15 h2 _x4 h13
theorem c21242 (_x3 : p false 0 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c21238 h t _x21 _x14)
  have h5 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p false 2 4 := fun t => c18922 h h0 h1 t _x3 h4
  have h10 : ¬ p false 1 4 := fun t => c19031 h h1 t h4 _x3 _x14
  have h11 : ¬ p false 0 1 := fun t => c18898 h t h1 _x3 _x14 h6
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h15 : ¬ p true 1 3 := fun t => c233 h _x25 h7 t _x32 _x36 h12
  have h16 : ¬ p true 2 5 := fun t => c427 h _x25 h14 _x32 h8 t h12
  have h17 : ¬ p true 3 6 := fun t => c169 h h7 h14 h13 h12 _x36 t
  have h18 : ¬ p true 0 5 := fun t => c397 h t h14 h13 h12 _x36 h8
  have h19 : ¬ p true 2 3 := fun t => c241 h _x25 h7 t _x36 _x32 h13
  exact c1691 h h15 h19 h2 h17 h18 h3 h16 h5
theorem c21243 (_x11 : ¬ p false 1 6) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 4 6 := fun t => c21241 h t _x2 _x15 _x4 _x21 _x14
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c21238 h t _x21 _x14)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h8 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h13 : ¬ p false 0 3 := fun t => c21242 h t h12 h4 h5 _x21 _x14
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1134 h t _x2 h13 _x4 _x11 _x15 h1 _x21)
  have h15 : ¬ p false 2 3 := fun t => c18939 h t h0 h6 h9 h14
  have h16 : ¬ p false 2 4 := fun t => c18931 h h0 h14 h7 t h6
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : ¬ p true 1 4 := fun t => c241 h h5 h10 h17 h4 h12 t
  have h20 : ¬ p true 3 5 := fun t => c629 h h5 h3 h17 t h11 h2
  have h21 : ¬ p true 1 3 := fun t => c205 h h5 h3 h17 t h12 h2
  have h22 : ¬ p true 2 5 := fun t => c677 h h5 h10 h17 t h11 h2
  have h23 : ¬ p true 1 2 := fun t => c237 h h5 h10 h17 t h12 h2
  have h24 : ¬ p true 0 5 := fun t => c673 h t h10 h17 h18 h2 h11
  have h25 : ¬ p true 0 1 := fun t => c187 h h10 t h12 h2 h18 h17
  exact c1361 h h25 h23 h21 h19 h24 h22 h20 h8
theorem c21244 (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c18882 h t _x40 _x29 _x26 _x39 _x33 _x32 _x35 _x38 _x41 _x23)
  have h1 : ¬ p true 1 4 := fun t => c197 h _x24 _x23 h0 t _x41 _x39
  have h2 : ¬ p true 0 1 := fun t => c149 h _x24 t h0 _x34 _x41 _x39
  exact c1346 h h2 _x29 h1 _x32 _x26 _x35 _x38 _x40
theorem c21245 (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x21 : ¬ p false 5 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1132 h t _x2 _x3 _x4 _x15 _x18 _x20 _x21)
  have h9 : ¬ p false 2 3 := fun t => c18939 h t h0 _x5 h6 h8
  have h10 : ¬ p false 2 4 := fun t => c18931 h h0 h8 _x17 t _x5
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : ¬ p true 3 5 := fun t => c629 h h5 h3 h11 t h7 h2
  have h14 : ¬ p true 2 5 := fun t => c677 h h5 _x24 h11 t h7 h2
  have h15 : ¬ p true 0 5 := fun t => c673 h t _x24 h11 h12 h2 h7
  have h16 : ¬ p true 1 6 := fun t => c21058 h t _x40 h15 h13 _x24 h11 h3 h5 h8 h12 h14 h2
  have h17 : p true 1 3 := Classical.byContradiction (fun t => c21244 h t h16 h15 h14 h13 h12 h11 h1 h2 h3 _x40 _x24)
  have h18 : ¬ p true 1 4 := fun t => c18613 h _x3 t h4 h17 h12
  have h19 : ¬ p true 1 2 := fun t => c229 h h5 _x24 h17 t h4 h2
  have h20 : ¬ p true 0 1 := fun t => c165 h h3 t h17 h1 h2 h12
  exact c1351 h h20 h19 h18 h16 h15 h14 h13 _x40
theorem c21246 (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c21238 h t _x21 _x14)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h5 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h8 : ¬ p false 4 6 := fun t => c21241 h t _x2 _x15 _x4 _x21 _x14
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c21243 h t _x2 _x15 _x4 _x21 _x14)
  have h10 : ¬ p false 3 6 := fun t => c18957 h t h1 h9 h6 _x14
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c21245 h t h10 h8 _x2 _x15 _x4 h3 h4 h5 h7 _x21)
  have h13 : ¬ p false 2 4 := fun t => c18922 h h0 h1 t h12 h3
  have h14 : ¬ p false 1 4 := fun t => c19031 h h1 t h3 h12 _x14
  have h15 : ¬ p false 0 1 := fun t => c18898 h t h1 h12 _x14 h6
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  exact c169 h h7 h18 h17 h16 h2 h11
theorem c21247 (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c21238 h t _x21 _x14)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h7 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c21246 h t _x15 _x4 _x21 _x14)
  have h13 : ¬ p false 1 3 := fun t => c18933 h h5 h0 h12 t h8
  have h14 : ¬ p false 1 4 := fun t => c18932 h h6 h0 t h12 h5
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h13 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : ¬ p true 0 5 := fun t => c10284 h t h15
  have h18 : ¬ p true 2 4 := fun t => c231 h h1 h9 h15 h16 t h11
  have h19 : ¬ p true 3 5 := fun t => c587 h h1 h4 h16 h15 t h10
  have h20 : ¬ p true 2 3 := fun t => c253 h h1 h4 h16 h15 t h11
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h22 : ¬ p true 3 6 := fun t => c13313 h h9 h4 h11 h16 h10 h18 t h15
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h24 : ¬ p false 4 6 := fun t => c19014 h h2 t h23 h21 h6
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c20 h h24 t)
  have h26 : ¬ p true 1 2 := fun t => c229 h h4 h9 h15 t h11 h25
  have h27 : ¬ p true 0 2 := fun t => c225 h h9 t h11 h25 h16 h15
  exact c1561 h h27 h26 h20 h18 h17 h3 h19 h7
theorem c21248 (_x34 : ¬ p true 2 4) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 2 6 := fun t => c13313 h _x24 _x25 t _x30 _x42 _x34 _x39 _x29
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c20271 h h1 _x41 h2 _x40 _x38 t _x24 _x34 _x30 _x39)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c20339 h _x38 h2 t _x25 _x40 h0 h1 _x34 _x30 _x39)
  exact c203 h h0 h4 h3 _x29 _x30 _x41
theorem c21249 (_x13 : p false 2 4) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x21 : ¬ p false 5 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 3 6 := fun t => c18953 h h0 t h1 _x15 h3
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 4 6 := fun t => c19018 h h0 t _x15 _x17 h1
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : ¬ p false 1 6 := fun t => c856 h t h0 _x17 h1 _x13 _x15
  have h11 : ¬ p false 0 1 := fun t => c18931 h h1 t _x17 _x13 _x5
  have h12 : ¬ p false 0 3 := fun t => c18922 h h0 h1 _x13 t _x5
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c1133 h h11 t h12 _x4 h10 h4 h6 _x21)
  have h16 : ¬ p false 1 3 := fun t => c18933 h _x5 h1 h15 t h3
  have h17 : ¬ p false 1 4 := fun t => c18932 h _x17 h1 t h15 _x5
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h16 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : ¬ p true 0 5 := fun t => c10284 h t h18
  have h21 : ¬ p true 3 5 := fun t => c509 h h8 h14 h18 t h9 h7
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c21248 h t h21 h19 h18 h5 h7 h8 _x40 _x24 h9)
  have h23 : ¬ p true 0 2 := fun t => c211 h h2 t h22 h19 h18 h5
  have h24 : ¬ p true 2 3 := fun t => c257 h h2 h8 h22 t h18 h13
  have h25 : ¬ p true 1 2 := fun t => c227 h h2 _x24 h18 t h22 h7
  exact c20034 h h21 h14 h24 h25 _x24 h20 h23 h22 h19 h5
theorem c21250 (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x30 : p true 1 4) (_x13 : ¬ p false 2 4) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : ¬ p true 1 2 := fun t => c227 h h2 _x24 _x29 t h4 h6
  have h11 : ¬ p true 3 5 := fun t => c587 h h2 h7 _x30 _x29 t _x42
  have h12 : ¬ p true 0 2 := fun t => c211 h h2 t h4 _x30 _x29 h5
  have h13 : ¬ p true 2 6 := fun t => c231 h h2 _x24 _x29 _x30 h4 t
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c1556 h h12 h10 t h13 h9 h0 h11 _x40)
  have h16 : ¬ p false 0 3 := fun t => c18952 h h1 h3 h8 h14 t
  have h17 : ¬ p false 1 3 := fun t => c18933 h _x5 h3 h14 t h8
  have h18 : ¬ p true 0 1 := fun t => c155 h h2 t _x29 h15 h4 h6
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c1630 h h16 h17 t _x18 _x4 _x9 _x13 _x20)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  exact c18939 h h19 h3 _x5 h8 h20
theorem c21251 (_x8 : p false 1 3) (_x30 : p true 1 4) (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h3 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c21238 h t _x21 _x14)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c21247 h t _x4 _x21 _x14)
  have h7 : ¬ p false 2 4 := fun t => c21249 h t h6 _x4 h5 h4 h3 h2 _x21
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h10 : ¬ p false 3 6 := fun t => c18953 h h0 t h1 h6 h9
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p false 0 2 := fun t => c18933 h h5 h1 t _x8 h9
  have h13 : ¬ p false 1 6 := fun t => c806 h t _x8 h1 h9 _x14 h6
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  exact c213 h h2 h14 h8 _x30 h15 h11
theorem c21252 (_x30 : p true 1 4) (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h4 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c21238 h t _x21 _x14)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c21247 h t _x4 _x21 _x14)
  have h8 : ¬ p false 2 4 := fun t => c21249 h t h7 _x4 h6 h5 h4 h3 _x21
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h11 : ¬ p false 3 6 := fun t => c18953 h h0 t h2 h7 h10
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p false 4 6 := fun t => c19018 h h0 t h7 h5 h2
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h15 : ¬ p false 1 3 := fun t => c21251 h t _x30 _x4 _x21 _x14
  have h16 : p true 1 3 := Classical.byContradiction (fun t => c8 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c211 h h1 t h9 _x30 h16 h12
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c21250 h h16 t _x30 h8 h11 h13 _x4 h6 h4 h3 h14)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  exact c18932 h h5 h2 h18 h19 h6
theorem c21253 (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c21238 h t _x21 _x14)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h4 : ¬ p true 4 5 := fun t => c21217 h t _x21 _x14
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c21169 h t _x21 _x14)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c21247 h t _x4 _x21 _x14)
  have h10 : ¬ p false 4 6 := fun t => c19018 h h0 t h9 h3 h1
  have h11 : ¬ p false 3 6 := fun t => c18953 h h0 t h1 h9 h5
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : ¬ p false 2 4 := fun t => c21249 h t h9 _x4 h2 h3 h4 h6 _x21
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c705 h h8 h6 h13 h7 t h15
  have h17 : ¬ p true 1 4 := fun t => c21252 h t _x4 _x21 _x14
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 0 2 := fun t => c18932 h h3 h1 h18 t h2
  have h20 : ¬ p false 1 6 := fun t => c838 h t h18 h1 h3 _x14 h9
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c19102 h h1 h11 _x4 h19 h20 _x14 h10 h18 _x21 t)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h24 : ¬ p true 3 5 := fun t => c645 h h6 h21 h15 h12 h7 t
  have h25 : ¬ p false 2 3 := fun t => c18939 h t h1 h2 h5 h22
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h27 : ¬ p true 0 5 := fun t => c673 h t h6 h26 h15 h12 h7
  exact c21058 h h23 h4 h27 h24 h6 h26 h21 h8 h22 h15 h16 h12
theorem c21254 (_x34 : p true 2 4) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c21253 h t _x21 _x14)
  have h5 : ¬ p false 0 1 := fun t => c18995 h h4 h1 h3 _x14 t
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c21238 h t _x21 _x14)
  have h9 : ¬ p false 2 3 := fun t => c18927 h h0 h1 t h8 h4
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p false 1 3 := fun t => c19000 h h1 h8 h4 _x14 t
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c257 h h2 h6 _x34 h10 h12 t
  have h14 : ¬ p true 4 6 := fun t => c155 h h2 h7 h12 h10 _x34 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  exact c18941 h h16 h8 _x14 h15 h4
theorem c21255 (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 2 5 := fun t => c275 h h0 _x22 _x29 _x33 t _x42
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : ¬ p true 4 6 := fun t => c157 h _x25 _x22 _x29 _x33 _x36 t
  have h6 : ¬ p true 1 4 := fun t => c253 h h0 _x25 t _x29 _x33 _x36
  have h7 : ¬ p true 3 5 := fun t => c281 h _x23 _x22 _x29 t _x42 _x36
  exact c1791 h h6 _x34 h1 h5 h4 h2 h3 h7
theorem c21256 (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21231 h t _x21 _x14)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c21238 h t _x21 _x14)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c21253 h t _x21 _x14)
  have h6 : ¬ p false 0 2 := fun t => c21199 h t h5 _x14
  have h7 : ¬ p false 1 3 := fun t => c19000 h h1 h4 h5 _x14 t
  have h8 : ¬ p false 2 3 := fun t => c18927 h h0 h1 t h4 h5
  have h9 : ¬ p false 0 1 := fun t => c18995 h h5 h1 h3 _x14 t
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h9)
  have h15 : ¬ p true 2 4 := fun t => c21254 h t _x21 _x14
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p true 2 6 := fun t => c21255 h t h15 h14 h13 h12 h11 h10 h2
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c19018 h h0 t h18 h3 h1
  have h20 : ¬ p false 1 6 := fun t => c856 h t h0 h3 h1 h16 h18
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  exact c205 h h14 h10 h12 h11 h22 h21
theorem c21257 (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c18922 h h1 h2 h4 t h6
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h10 : ¬ p false 0 1 := fun t => c18931 h h2 t h9 h4 h6
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c561 h _x25 h8 _x29 _x32 _x42 t
  have h13 : ¬ p true 3 5 := fun t => c509 h _x25 h11 _x29 t _x42 _x41
  exact c1551 h _x23 _x28 _x34 _x36 h5 h3 h13 h12
theorem c21258 (_x29 : p true 1 3) (_x41 : p true 4 6) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x21 : p false 5 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : ¬ p false 1 6 := fun t => c18979 h _x21 h1 t h5 h7
  have h10 : ¬ p false 0 1 := fun t => c18931 h h1 t h7 h5 h8
  have h11 : ¬ p false 0 3 := fun t => c18922 h h2 h1 h5 t h8
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h15 : ¬ p true 0 2 := fun t => c205 h _x25 t _x33 _x29 h12 _x41
  have h16 : ¬ p true 1 2 := fun t => c237 h _x25 h14 _x33 t h12 _x41
  have h17 : ¬ p true 2 6 := fun t => c157 h _x25 h13 _x29 _x33 t _x41
  have h18 : ¬ p true 5 6 := fun t => c21257 h t h17 h16 h15 h12 _x29 _x41 _x25 _x34
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c1549 h h15 h16 _x34 h17 h6 h3 t h18)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c1550 h h15 h16 _x34 h17 h6 h3 t h18)
  exact c605 h h4 _x25 h19 h20 _x29 h12
theorem c21259 (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 3 6 := fun t => c18891 h h1 t h3 h4 h2
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 1 2 := fun t => c145 h _x25 _x22 t _x33 h6 _x41
  have h8 : ¬ p true 1 3 := fun t => c21258 h t _x41 _x33 _x25 _x34 h3
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c802 h t h9 h2 h4 _x14 h3
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p false 2 6 := fun t => c804 h h1 h9 h2 h4 t h3
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p false 4 6 := fun t => c18978 h t h3 h9 h2 _x14
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h16 : ¬ p false 0 4 := fun t => c21199 h h15 t _x14
  have h17 : ¬ p false 0 5 := fun t => c94 h t h15 h4 h2 h9 h1
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c303 h h18 _x22 h11 h6 _x33 t
  have h20 : ¬ p true 3 5 := fun t => c727 h h18 _x25 _x41 h13 _x33 t
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c1461 h _x23 h7 _x34 h19 t h8 h0 h20)
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h23 : ¬ p true 1 4 := fun t => c241 h _x25 h21 _x33 h13 h11 t
  have h24 : ¬ p false 0 1 := fun t => c64 h h15 t h1 h22 h2 h4
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c1121 h h24 t h16 h17 h10 h12 h5 h14)
  exact c14441 h h4 h24 h14 _x14 h17 h25 h26 h3 h1 h12 h2 h9
theorem c21260 (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 4 := fun t => c21232 h t _x8 _x17 _x14
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h4 : ¬ p false 1 6 := fun t => c802 h t _x8 h1 _x13 _x14 h3
  have h5 : ¬ p false 2 6 := fun t => c804 h h0 _x8 h1 _x13 t h3
  have h6 : ¬ p false 4 6 := fun t => c18978 h t h3 _x8 h1 _x14
  have h7 : ¬ p false 3 6 := fun t => c18891 h h0 t h3 _x13 h1
  have h8 : ¬ p false 0 5 := fun t => c19699 h _x17 h4 t _x1 _x14 _x8 _x13 _x9
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c1121 h _x1 t h2 h8 h4 h5 h7 h6)
  exact c14441 h _x13 _x1 h6 _x14 h8 _x9 h9 h3 h0 h5 h1 _x8
theorem c21261 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h3 : ¬ p false 1 6 := fun t => c802 h t _x8 h1 _x13 _x14 h2
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p false 3 6 := fun t => c18891 h h0 t h2 _x13 h1
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c209 h _x25 _x23 _x33 h6 h4 t
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c804 h h0 _x8 h1 _x13 t h2
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p false 4 6 := fun t => c18978 h t h2 _x8 h1 _x14
  have h12 : ¬ p true 4 5 := fun t => c631 h _x26 _x23 _x33 h6 _x41 t
  have h13 : ¬ p true 3 5 := fun t => c727 h _x26 _x25 _x41 h10 _x33 t
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : ¬ p false 0 4 := fun t => c21232 h t _x8 h15 _x14
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c21260 h t h15 h8 _x8 _x13 _x14)
  have h18 : ¬ p false 0 3 := fun t => c18898 h h17 h1 t _x14 h14
  have h19 : ¬ p false 0 2 := fun t => c40 h t h17 _x8 h1 h14 _x14
  have h20 : ¬ p false 0 5 := fun t => c18931 h h1 h17 h15 _x13 t
  exact c1116 h h19 h18 h16 h20 h3 h9 h5 h11
theorem c21262 (_x5 : p false 0 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h3 : ¬ p false 2 6 := fun t => c804 h h0 _x8 h1 _x13 t h2
  have h4 : ¬ p false 4 6 := fun t => c18978 h t h2 _x8 h1 _x14
  have h5 : ¬ p false 0 3 := fun t => c18922 h h0 h1 _x13 t _x5
  have h6 : ¬ p false 0 1 := fun t => c38 h _x5 t _x8 h1 _x13 _x14
  have h7 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 h1 _x8 h0
  exact c17356 h h1 h5 _x13 h2 h0 h7 _x14 h4 h3 _x8 h6
theorem c21263 (_x41 : p true 4 6) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h4 : ¬ p true 1 3 := fun t => c21258 h t _x41 _x33 _x25 _x34 h3
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c804 h h0 h5 h1 h2 t h3
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p false 0 5 := fun t => c21262 h t h5 h2 _x14
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c727 h h9 _x25 _x41 h7 _x33 t
  have h11 : ¬ p true 0 2 := fun t => c21261 h h9 t h5 _x41 _x33 _x25 h2 _x14
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h14 : ¬ p true 0 1 := fun t => c21259 h h11 t _x41 _x33 _x25 _x34 _x14
  have h15 : ¬ p false 0 1 := fun t => c64 h h13 t h0 h12 h1 h2
  exact c1 h h15 h14
theorem c21264 (_x33 : p true 2 3) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h8 : ¬ p true 4 6 := fun t => c21263 h t _x33 _x25 _x34 _x14
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c18978 h h9 h7 t h1 _x14
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h11
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 h11)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : ¬ p false 0 1 := fun t => c18931 h h1 t h13 h6 h14
  have h16 : ¬ p false 2 6 := fun t => c19018 h h2 h9 t h13 h1
  have h17 : ¬ p false 0 3 := fun t => c18922 h h2 h1 h6 t h14
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h21 : ¬ p true 1 4 := fun t => c253 h h4 _x25 t h11 _x33 h19
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h23 : ¬ p false 0 2 := fun t => c18916 h h22 h14 h9 h7 t
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h25 : ¬ p true 5 6 := fun t => c21255 h h19 _x34 _x25 h18 _x33 h11 h24 t
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c1790 h h21 _x34 h5 h8 h12 h3 t h25)
  exact c15817 h h26 _x34 h25 h8 h5 h21 h19 h20 h18 h4 h11
theorem c21265 (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x29 : p true 1 3) (_x20 : ¬ p false 4 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x18 : ¬ p false 3 6) (_x34 : ¬ p true 2 4) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c18922 h h1 h2 h5 t h7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h11 : ¬ p false 0 1 := fun t => c18931 h h2 t h10 h5 h7
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h14 : ¬ p false 0 4 := fun t => c18927 h h1 h2 h13 h7 t
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c1136 h h11 t h8 h14 _x11 _x15 _x18 _x20)
  have h19 : ¬ p true 1 2 := fun t => c229 h _x25 h9 _x29 t h17 h15
  have h20 : ¬ p false 1 4 := fun t => c18932 h h10 h2 t h18 h7
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : ¬ p true 0 2 := fun t => c225 h h9 t h17 h15 h21 _x29
  have h23 : ¬ p true 5 6 := fun t => c13313 h h9 _x25 h17 h21 t _x34 h16 _x29
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c1560 h h22 h19 _x33 _x34 h6 h3 t h23)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c1559 h h22 h19 _x33 _x34 h6 h3 t h23)
  exact c507 h h4 h12 _x29 h24 h25 h15
theorem c21266 (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c18922 h h1 h2 h5 t h7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h11 : ¬ p false 0 1 := fun t => c18931 h h2 t h10 h5 h7
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c229 h _x25 h9 _x29 t _x36 _x41
  have h14 : ¬ p true 5 6 := fun t => c13313 h h9 _x25 _x36 _x30 t _x34 _x39 _x29
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c1560 h _x23 h13 _x33 _x34 h6 h3 t h14)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c1559 h _x23 h13 _x33 _x34 h6 h3 t h14)
  exact c507 h h4 h12 _x29 h15 h16 _x41
theorem c21267 (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h8 : ¬ p false 0 1 := fun t => c18931 h h1 t h7 h4 h6
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c1545 h _x23 _x33 _x34 _x36 h5 h2 t _x42)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c1544 h _x23 _x33 _x34 _x36 h5 h2 t _x42)
  exact c507 h h3 h9 _x29 h10 h11 _x41
theorem c21268 (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c18922 h h1 h2 h4 t h6
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h10 : ¬ p false 0 1 := fun t => c18931 h h2 t h9 h4 h6
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c21266 h t _x23 _x30 _x29 _x41 _x33 _x25 _x39 _x34
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21267 h t h12 _x23 _x29 _x41 _x33 _x34)
  have h14 : ¬ p true 4 5 := fun t => c561 h _x25 h8 _x29 _x32 h13 t
  have h15 : ¬ p true 3 5 := fun t => c509 h _x25 h11 _x29 t h13 _x41
  exact c20339 h h15 h12 _x23 _x25 h14 h3 h5 _x34 _x30 _x39
theorem c21269 (_x29 : p true 1 3) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x21 : p false 5 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 4 6 := fun t => c18890 h h1 t h5 _x21 h2
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p false 3 6 := fun t => c18891 h h1 t _x21 h8 h2
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : ¬ p false 1 6 := fun t => c18979 h _x21 h2 t h8 h12
  have h15 : ¬ p false 0 3 := fun t => c18922 h h1 h2 h8 t h13
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c21265 h t h14 _x29 h6 _x33 _x25 h9 _x34)
  have h19 : ¬ p false 1 4 := fun t => c18981 h _x21 h2 h12 h18 t
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c21268 h t h20 h16 _x29 h7 _x33 _x25 h10 _x34)
  have h22 : ¬ p true 1 2 := fun t => c193 h _x25 h21 t _x29 h10 h7
  have h23 : ¬ p true 3 5 := fun t => c5792 h h5 _x29 t h21
  have h24 : ¬ p true 2 6 := fun t => c225 h h17 h21 t h7 h20 _x29
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c1541 h h22 _x33 _x34 h24 h11 h3 h23 t)
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c1540 h h22 _x33 _x34 h24 h11 h3 h23 t)
  exact c551 h h4 h17 _x29 h20 h25 h26
theorem c21270 (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c1116 h t _x3 _x4 _x5 _x11 _x15 _x18 _x20)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1121 h t _x3 _x4 _x5 _x11 _x15 _x18 _x20)
  exact c64 h h2 h3 h0 _x17 h1 _x13
theorem c21271 (_x30 : p true 1 4) (_x23 : p true 0 2) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h6 : ¬ p false 3 6 := fun t => c18891 h h0 t h5 _x13 h1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c459 h h2 _x23 h4 h3 _x30 t
  have h9 : ¬ p true 3 5 := fun t => c593 h h2 _x25 _x30 h3 h7 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c21270 h t h11 _x4 _x5 _x11 _x15 _x20 h6 _x13)
  have h13 : ¬ p false 0 2 := fun t => c18952 h h0 h1 h10 t h12
  have h14 : ¬ p false 0 1 := fun t => c18898 h t h1 h12 _x14 h10
  exact c1126 h h14 h13 _x4 _x5 _x11 _x15 h6 _x20
theorem c21272 (_x17 : p false 3 5) (_x9 : p false 1 4) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 5 := fun t => c21262 h t _x8 _x13 _x14
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h4 : ¬ p false 1 6 := fun t => c802 h t _x8 h1 _x13 _x14 h3
  have h5 : ¬ p false 2 6 := fun t => c804 h h0 _x8 h1 _x13 t h3
  have h6 : ¬ p false 3 6 := fun t => c18891 h h0 t h3 _x13 h1
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c21270 h t _x17 _x4 h2 h4 h5 _x20 h6 _x13)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c21260 h t _x17 _x9 _x8 _x13 _x14)
  exact c48 h h7 h8 _x9 _x13 _x14 _x17
theorem c21273 (_x3 : p false 0 3) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 5 := fun t => c21262 h t _x8 _x13 _x14
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h4 : ¬ p false 2 6 := fun t => c804 h h0 _x8 h1 _x13 t h3
  have h5 : ¬ p false 4 6 := fun t => c18890 h h0 t _x12 h3 h1
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c14441 h _x13 t h5 _x14 h2 _x9 _x3 h3 h0 h4 h1 _x8)
  exact c54 h _x3 h6 _x9 _x19 _x14 _x12
theorem c21274 (_x23 : p true 0 2) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h3 : ¬ p false 2 6 := fun t => c804 h h0 _x8 h1 _x13 t h2
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p false 0 4 := fun t => c21224 h t _x12 _x8 _x14
  have h6 : ¬ p false 0 5 := fun t => c21262 h t _x8 _x13 _x14
  have h7 : ¬ p false 1 6 := fun t => c802 h t _x8 h1 _x13 _x14 h2
  have h8 : ¬ p false 4 6 := fun t => c18890 h h0 t _x12 h2 h1
  have h9 : ¬ p false 3 6 := fun t => c18891 h h0 t h2 _x13 h1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c21271 h t _x23 h5 h6 h7 h3 h8 _x25 _x13 _x14
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c21272 h t h12 h5 _x8 h8 _x13 _x14
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c661 h _x25 _x23 h4 h10 h14 t
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c21273 h t h16 h12 _x8 _x12 _x13 _x14
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c1116 h t h17 h5 h6 h7 h3 h9 h8)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1121 h t h17 h5 h6 h7 h3 h9 h8)
  exact c68 h h18 h19 h0 h16 h1 _x12
theorem c21275 (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) (_x20 : ¬ p false 4 6) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 5 := fun t => c21262 h t _x8 _x13 _x14
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h5 : ¬ p false 1 6 := fun t => c802 h t _x8 h1 _x13 _x14 h4
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p false 2 6 := fun t => c804 h h0 _x8 h1 _x13 t h4
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : ¬ p false 3 6 := fun t => c18891 h h0 t h4 _x13 h1
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1121 h t _x3 _x4 h2 h5 h7 h10 _x20)
  have h14 : ¬ p false 3 5 := fun t => c21270 h _x3 t _x4 h2 h5 h7 _x20 h10 _x13
  have h15 : ¬ p false 4 5 := fun t => c40 h _x2 h13 _x8 h1 t _x14
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : ¬ p true 1 4 := fun t => c593 h h3 _x25 t h6 h11 h16
  exact c21196 h h18 _x25 h8 h16 h9 h17 h12
theorem c21276 (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h5 : ¬ p true 2 3 := fun t => c21264 h t _x25 _x34 _x14
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c18890 h h0 t h6 h4 h1
  have h8 : ¬ p true 1 3 := fun t => c21269 h t h5 _x25 _x34 h4
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c804 h h0 h9 h1 h3 t h4
  have h11 : ¬ p false 0 4 := fun t => c21224 h t h6 h9 _x14
  have h12 : ¬ p true 0 2 := fun t => c21274 h t h9 h6 _x25 h3 _x14
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c21275 h t h13 h11 h9 h7 _x25 h3 _x14)
  have h15 : ¬ p false 0 1 := fun t => c60 h h14 t h0 _x14 h3 h1
  have h16 : ¬ p false 4 5 := fun t => c18952 h h0 h1 t h13 h14
  exact c17367 h h16 h10 h2 h9 h15
theorem c21277 (_x34 : ¬ p true 2 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p true 0 4 := fun t => c21276 h t _x34 _x14
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h8 t)
  have h11 : ¬ p false 2 6 := fun t => c414 h h9 h10 h1 h6 t h7
  have h12 : ¬ p false 1 6 := fun t => c426 h h9 h10 t h6 _x14 h7
  have h13 : ¬ p false 0 2 := fun t => c21199 h t h9 _x14
  have h14 : ¬ p false 3 5 := fun t => c18995 h h9 h0 t _x14 h10
  have h15 : ¬ p false 0 3 := fun t => c60 h t h10 h1 _x14 h7 h0
  have h16 : ¬ p false 2 3 := fun t => c58 h h9 h10 h1 _x14 t h0
  have h17 : ¬ p false 4 6 := fun t => c18903 h t h6 h10 h9 _x14
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h22 : ¬ p true 1 3 := fun t => c6727 h h14 h2 t
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c1731 h h15 t h16 h14 h2 h12 h11 h17)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h27 : ¬ p true 4 5 := fun t => c665 h h24 h20 h18 h26 t h21
  have h28 : ¬ p false 0 5 := fun t => c21262 h t h23 h7 _x14
  have h29 : p true 0 5 := Classical.byContradiction (fun t => c5 h h28 t)
  have h30 : ¬ p true 1 2 := fun t => c381 h h3 h29 h21 h25 t h19
  have h31 : ¬ p true 0 1 := fun t => c299 h h29 t h19 h18 h25 h21
  exact c1311 h h31 h30 h22 h5 h8 _x34 h4 h27
theorem c21278 (_x8 : p false 1 3) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h6 : ¬ p false 3 6 := fun t => c18891 h h0 t h5 _x13 h2
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h10 : ¬ p false 1 6 := fun t => c802 h t _x8 h2 _x13 _x14 h5
  have h11 : ¬ p false 0 5 := fun t => c21262 h t _x8 _x13 _x14
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c699 h h12 h3 h7 h4 h9 t
  have h14 : ¬ p true 3 5 := fun t => c735 h h1 h12 t _x33 h9 h8
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : ¬ p false 0 2 := fun t => c44 h t _x1 _x8 h16 h15 _x13
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c19718 h _x15 _x20 h17 h15 h11 _x3 t h10 _x8 _x13)
  exact c18995 h h18 h2 h16 _x14 _x1
theorem c21279 (_x1 : p false 0 1) (_x33 : p true 2 3) (_x14 : p false 2 5) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : ¬ p false 1 3 := fun t => c21278 h t _x1 _x33 _x3 _x15 _x13 _x20 _x14
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h1 h3)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  exact c18931 h h0 _x1 h5 _x13 h6
theorem c21280 (_x33 : p true 2 3) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h6 : ¬ p false 0 1 := fun t => c21279 h t _x33 _x14 _x3 _x15 _x13 _x20
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h9 : ¬ p true 1 3 := fun t => c157 h h8 h7 t _x33 h2 h3
  have h10 : ¬ p true 1 6 := fun t => c187 h h1 h7 t h3 h4 _x33
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  exact c802 h h12 h11 h0 _x13 _x14 h5
theorem c21281 (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h4 : ¬ p false 3 6 := fun t => c18891 h h0 t h3 _x13 h1
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : ¬ p true 1 3 := fun t => c163 h h8 h7 t h5 h2 h6
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c802 h t h10 h1 _x13 _x14 h3
  have h12 : ¬ p false 0 5 := fun t => c21262 h t h10 _x13 _x14
  have h13 : ¬ p false 0 4 := fun t => c21224 h t _x12 h10 _x14
  exact c21019 h h12 h11 _x1 _x3 _x15 _x12 h13 h4
theorem c21282 (_x8 : p false 1 3) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 2 3 := fun t => c21280 h t _x3 _x15 _x13 _x20 _x14
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c21281 h t h3 _x3 _x15 _x13 _x14)
  have h5 : ¬ p false 0 4 := fun t => c58 h t h4 h0 _x14 h3 h1
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h8 : ¬ p false 3 6 := fun t => c18891 h h0 t h7 _x13 h1
  have h9 : ¬ p false 1 6 := fun t => c802 h t _x8 h1 _x13 _x14 h7
  have h10 : ¬ p false 0 5 := fun t => c21262 h t _x8 _x13 _x14
  have h11 : ¬ p false 0 2 := fun t => c21275 h _x3 t h5 _x8 _x20 h6 _x13 _x14
  exact c1116 h h11 _x3 h5 h10 h9 _x15 h8 _x20
theorem c21283 (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : ¬ p true 2 3 := fun t => c21280 h t _x3 _x15 _x13 _x20 _x14
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c21281 h t h3 _x3 _x15 _x13 _x14)
  have h5 : ¬ p false 1 3 := fun t => c21282 h t _x3 _x15 _x13 _x20 _x14
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h1 h6)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  exact c18931 h h0 h4 h8 _x13 h9
theorem c21284 (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h4 : ¬ p false 3 6 := fun t => c18891 h h1 t h3 _x13 h2
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c21283 h t _x15 _x14 _x13 _x20)
  have h6 : ¬ p false 0 5 := fun t => c18922 h h1 h2 _x13 h5 t
  have h7 : ¬ p false 0 1 := fun t => c60 h h5 t h1 _x14 _x13 h2
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c802 h t h10 h2 _x13 _x14 h3
  have h12 : ¬ p false 0 4 := fun t => c112 h t h5 h10 h1 _x14 _x13
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t _x15 h0 h10 h7)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c1126 h h7 t h12 h6 h11 _x15 h4 _x20)
  exact c18952 h h1 h2 h13 h14 h5
theorem c21285 (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h6 : ¬ p false 3 6 := fun t => c18891 h h1 t h5 _x13 h2
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c21284 h t _x13 _x20 _x14)
  have h9 : ¬ p false 1 3 := fun t => c804 h h1 t h2 _x13 h8 h5
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h10
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 h10)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : ¬ p false 1 6 := fun t => c18979 h h5 h2 t _x13 h12
  have h15 : ¬ p false 1 4 := fun t => c18981 h h5 h2 h12 h8 t
  have h16 : ¬ p false 0 3 := fun t => c18922 h h1 h2 _x13 t h13
  have h17 : ¬ p false 0 1 := fun t => c18931 h h2 t h12 _x13 h13
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h17)
  have h23 : ¬ p true 2 3 := fun t => c187 h h20 h21 h18 h3 h4 t
  have h24 : ¬ p true 0 2 := fun t => c217 h h20 t h4 h3 h18 h10
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c11921 h h18 t h21 h22 h7 h3 h20 h4 h10)
  have h26 : ¬ p true 1 2 := fun t => c247 h h22 h20 h7 h18 t h4
  have h27 : p true 3 5 := Classical.byContradiction (fun t => c20034 h t h21 h23 h26 h20 h11 h24 h4 h19 h7)
  exact c509 h h22 h21 h10 h27 h25 h3
theorem c21286 (_x39 : p true 3 6) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 2 3 := fun t => c155 h h0 h2 _x29 t _x34 _x41
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : ¬ p true 1 2 := fun t => c227 h h0 _x24 _x29 t _x34 _x41
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c11921 h _x32 t h2 h4 _x39 _x41 _x24 _x34 _x29)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c20034 h t h2 h3 h5 _x24 h6 h1 _x34 _x30 _x39)
  exact c509 h h4 h2 _x29 h8 h7 _x41
theorem c21287 (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x24 : p true 0 3) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 2 3 := fun t => c155 h h2 h4 _x29 t _x34 _x41
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : ¬ p true 2 6 := fun t => c231 h h2 _x24 _x29 _x30 _x34 t
  have h8 : ¬ p true 1 2 := fun t => c227 h h2 _x24 _x29 t _x34 _x41
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h11 : ¬ p true 3 6 := fun t => c21286 h t _x32 _x1 _x30 _x29 _x24 _x41 _x34
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c18953 h h1 h12 h0 _x15 t
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c551 h h2 _x24 _x29 _x30 h14 t
  have h16 : ¬ p true 3 5 := fun t => c605 h h2 h6 h14 t _x29 _x32
  exact c1555 h h10 h8 h5 h7 h9 h3 h16 h15
theorem c21288 (_x1 : ¬ p false 0 1) (_x29 : p true 1 3) (_x24 : p true 0 3) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h6 : ¬ p false 1 4 := fun t => c18981 h h4 h1 h5 _x15 t
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : ¬ p true 1 2 := fun t => c227 h h3 _x24 _x29 t h8 h9
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 2 3 := fun t => c155 h h3 h12 _x29 t h8 h9
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p true 1 6 := fun t => c21287 h t _x1 h7 _x29 _x24 _x15 h9 h8
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c20592 h h5 h14 h4 h16 _x20 _x15 _x14 _x1 t
  have h18 : ¬ p false 4 5 := fun t => c860 h h16 h2 t h1 h14 _x15
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h21 : ¬ p true 0 2 := fun t => c211 h h3 t h8 h7 _x29 h19
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c20034 h t h12 h13 h10 _x24 h11 h21 h8 h7 h19)
  exact c507 h h3 h12 _x29 h22 h20 h9
theorem c21289 (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 h8)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : ¬ p false 1 4 := fun t => c18981 h h7 h1 h10 _x15 t
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c231 h h2 h3 h8 h13 h6 t
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c21288 h t h8 h3 _x15 _x20 _x14)
  have h16 : ¬ p false 3 6 := fun t => c18908 h t _x15 h10 h11 h15
  have h17 : ¬ p false 0 4 := fun t => c18995 h t h1 h10 _x14 h15
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c1630 h _x3 _x8 t h16 h17 h12 h4 _x20)
  have h21 : ¬ p false 1 6 := fun t => c298 h h11 h15 t _x15 h20 h10
  have h22 : ¬ p false 4 5 := fun t => c18939 h h20 h1 h11 t h15
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h25 : ¬ p true 2 3 := fun t => c257 h h2 h19 h6 t h8 h23
  have h26 : ¬ p true 5 6 := fun t => c551 h h2 h3 h8 h13 h24 t
  have h27 : ¬ p true 3 5 := fun t => c605 h h2 h19 h24 t h8 h23
  exact c19935 h h25 h5 h9 h14 h27 h26 h15 h2 h6 h13 h18
theorem c21290 (_x29 : p true 1 3) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x21 : p false 5 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h6 : ¬ p false 1 4 := fun t => c18981 h _x21 h1 h4 _x15 t
  have h7 : ¬ p false 0 2 := fun t => c280 h t _x1 _x8 h4 _x21 _x15
  have h8 : ¬ p false 2 3 := fun t => c276 h h5 _x1 _x8 t _x15 _x21
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  exact c203 h h2 h10 h11 _x29 h9 _x41
theorem c21291 (_x26 : ¬ p true 0 5) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c21289 h t _x3 _x15 _x20 _x14)
  have h5 : ¬ p true 1 3 := fun t => c21290 h t _x1 h4 _x15 h3 h2
  have h6 : ¬ p false 4 5 := fun t => c18989 h h2 h0 t _x15 h4
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h12 : ¬ p false 0 4 := fun t => c19000 h h0 h11 t _x14 h4
  have h13 : ¬ p false 2 3 := fun t => c276 h h11 _x1 h4 t _x15 h2
  have h14 : ¬ p false 3 6 := fun t => c282 h h11 _x1 h4 t _x15 _x14
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c1618 h _x3 h13 t h14 h12 h9 h6 _x20)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h19 : ¬ p false 1 4 := fun t => c18981 h h2 h0 h16 _x15 t
  have h20 : ¬ p true 2 5 := fun t => c723 h h1 h15 h7 t h17 h18
  have h21 : ¬ p true 5 6 := fun t => c671 h h1 h8 h17 h10 h7 t
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h23 : ¬ p true 1 2 := fun t => c235 h h1 h8 h17 t h22 h3
  have h24 : ¬ p true 0 1 := fun t => c167 h h1 t h22 h10 h17 h18
  have h25 : ¬ p true 1 6 := fun t => c239 h h1 h8 h17 h10 h22 t
  have h26 : ¬ p true 3 5 := fun t => c19996 h t _x1 h4 h12 h6 _x14 h15 h1 h10 h22 h18
  exact c1355 h h24 h23 h5 h25 _x26 h20 h26 h21
theorem c21292 (_x33 : p true 2 3) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c21291 h t _x1 _x3 _x15 _x20 _x14)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c21289 h t _x3 _x15 _x20 _x14)
  have h6 : ¬ p false 4 5 := fun t => c18989 h h4 h1 t _x15 h5
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h11 : ¬ p true 3 5 := fun t => c735 h h0 h3 t _x33 h10 h9
  have h12 : ¬ p true 3 6 := fun t => c739 h h0 h3 h7 h10 _x33 t
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : ¬ p false 1 4 := fun t => c18981 h h4 h1 h13 _x15 t
  have h16 : ¬ p false 0 2 := fun t => c280 h t _x1 h5 h13 h4 _x15
  have h17 : ¬ p false 0 5 := fun t => c18908 h h14 _x15 h13 t _x1
  exact c1014 h h16 _x3 h17 h2 h15 h8 h6 _x20
theorem c21293 (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c21289 h t _x3 _x15 _x20 _x14)
  have h6 : ¬ p false 4 5 := fun t => c18989 h h4 h0 t _x15 h5
  have h7 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h9 : ¬ p true 2 3 := fun t => c21292 h t _x1 _x3 _x15 _x20 _x14
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c21224 h t h10 h5 _x14
  have h12 : ¬ p false 1 4 := fun t => c836 h h2 t h0 h10 _x15 h4
  have h13 : ¬ p false 0 5 := fun t => c276 h t _x1 h5 h10 _x15 h4
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c1014 h t _x3 h13 h1 h12 h7 h6 _x20)
  have h17 : ¬ p false 3 6 := fun t => c296 h h16 _x1 h2 h4 t h10
  have h18 : ¬ p false 3 5 := fun t => c280 h h16 _x1 h5 t h4 _x15
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  exact c19996 h h20 _x1 h5 h11 h6 _x14 h14 h3 h8 h15 h19
theorem c21294 (_x33 : ¬ p true 2 3) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : ¬ p false 0 1 := fun t => c21293 h t _x3 _x15 _x20 _x14
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c21289 h t _x3 _x15 _x20 _x14)
  have h9 : ¬ p false 4 5 := fun t => c18989 h h7 h1 t _x15 h8
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h16 : ¬ p false 1 4 := fun t => c836 h h0 t h1 h15 _x15 h7
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c1019 h h5 _x3 t h2 h16 h12 h9 _x20)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c1029 h h5 t _x3 h2 h16 h12 h9 _x20)
  have h20 : ¬ p false 3 6 := fun t => c20598 h h18 h12 h9 h16 _x3 h15 _x20 _x15 h5 h8 t
  have h21 : ¬ p false 1 6 := fun t => c324 h h18 h19 h15 h8 t h7
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h24 : ¬ p true 1 2 := fun t => c149 h h11 h6 t h14 h13 h22
  have h25 : ¬ p true 5 6 := fun t => c521 h h11 h6 h17 h10 t h22
  have h26 : ¬ p true 3 5 := fun t => c519 h h3 h6 h17 h10 t h22
  have h27 : ¬ p true 2 6 := fun t => c169 h h11 h6 h17 h14 t h22
  have h28 : ¬ p true 0 2 := fun t => c213 h h11 t h14 h17 h23 h22
  have h29 : ¬ p true 0 5 := fun t => c579 h t h11 h22 h23 h17 h10
  exact c1555 h h28 h24 _x33 h27 h29 h4 h26 h25
theorem c21295 (_x9 : ¬ p false 1 4) (_x33 : p true 2 3) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c1019 h _x1 _x3 t h0 _x9 h3 _x19 _x20)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c1029 h _x1 t _x3 h0 _x9 h3 _x19 _x20)
  have h9 : ¬ p true 3 6 := fun t => c167 h h1 h2 h6 h4 _x33 t
  have h10 : ¬ p false 3 6 := fun t => c18917 h h7 t h8 _x8 h5
  exact c18 h h10 h9
theorem c21296 (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c21289 h t _x3 _x15 _x20 _x14)
  have h8 : ¬ p false 4 5 := fun t => c18989 h h5 h1 t _x15 h7
  have h9 : ¬ p false 0 1 := fun t => c21293 h t _x3 _x15 _x20 _x14
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : ¬ p false 0 4 := fun t => c17144 h t h7 h9
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c21294 h t _x3 _x15 _x20 _x14)
  have h13 : ¬ p true 1 6 := fun t => c187 h h6 h10 t h3 h4 h12
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c21295 h t h12 h9 h8 h7 _x3 _x20 _x14)
  have h16 : ¬ p false 3 6 := fun t => c18987 h t h5 h15 h1 _x14
  have h17 : ¬ p false 2 3 := fun t => c836 h h0 h15 h1 t _x15 h5
  exact c13888 h _x14 h16 h15 _x3 h17 _x20 h11 h2 h14 _x15 h1 h7
theorem c21297 (_x9 : p false 1 4) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h4 : ¬ p false 3 5 := fun t => c18981 h h3 h1 t _x15 _x9
  have h5 : ¬ p false 3 6 := fun t => c18987 h t h3 _x9 h1 _x14
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  exact c19052 h h2 h3 h7 h0 _x15 _x8 h1 h6 _x23
theorem c21298 (_x8 : p false 1 3) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c21296 h t _x15 _x20 _x14)
  have h5 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h8 : ¬ p false 0 5 := fun t => c18940 h h4 h7 _x15 _x8 t
  have h9 : ¬ p false 4 5 := fun t => c18989 h h7 h0 t _x15 _x8
  have h10 : ¬ p false 0 2 := fun t => c344 h h4 t _x15 h7 h2 _x8
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h14 : ¬ p false 1 4 := fun t => c21297 h t h13 _x8 _x15 _x14
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1024 h t h10 h8 h1 h14 h5 h9 _x20)
  have h16 : ¬ p false 3 6 := fun t => c18984 h t h7 _x14 h4 h15
  have h17 : ¬ p false 2 3 := fun t => c294 h h4 h15 h2 h7 _x15 t
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  exact c739 h h3 h11 h12 h6 h19 h18
theorem c21299 (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c21296 h t _x15 _x20 _x14)
  have h7 : ¬ p false 1 3 := fun t => c21298 h t _x15 _x20 _x14
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 h8)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : ¬ p false 1 4 := fun t => c18981 h h5 h3 h10 _x15 t
  have h13 : ¬ p false 0 1 := fun t => c18985 h h5 h6 t _x15 h10
  have h14 : ¬ p false 3 6 := fun t => c18923 h h2 t h6 h11 _x15
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h13)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h19 : ¬ p true 0 2 := fun t => c211 h h1 t h4 h15 h8 h18
  have h20 : ¬ p true 2 6 := fun t => c163 h h17 h16 h8 h18 t h4
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h22 : ¬ p false 1 6 := fun t => c18983 h h6 h10 t h5 h21
  have h23 : ¬ p false 4 5 := fun t => c18952 h h2 h3 t h21 h6
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  exact c19838 h h24 h8 h6 h17 h16 h19 h4 h25 h20 h18
theorem c21300 (_x1 : ¬ p false 0 1) (_x29 : p true 1 3) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h16 : ¬ p true 2 3 := fun t => c155 h h3 h14 _x29 t h12 h11
  have h17 : ¬ p true 3 6 := fun t => c163 h h15 h14 _x29 t h9 h12
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : ¬ p false 1 4 := fun t => c18987 h h19 h13 t h1 _x14
  have h21 : ¬ p false 1 6 := fun t => c19112 h h2 h19 _x14 h13 h6 h10 t h18
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h24 : ¬ p true 0 3 := fun t => c231 h h3 t _x29 h22 h12 h9
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c18613 h t h22 h9 _x29 h12)
  have h26 : ¬ p false 0 2 := fun t => c18982 h h2 h25 h19 h13 t
  have h27 : p true 0 2 := Classical.byContradiction (fun t => c2 h h26 t)
  have h28 : ¬ p true 4 5 := fun t => c17360 h h23 h25 h12 h27 t _x14 h11 h9 h3 _x1
  have h29 : p true 5 6 := Classical.byContradiction (fun t => c1694 h h24 h16 h4 h17 h7 h5 h28 t)
  have h30 : p true 2 5 := Classical.byContradiction (fun t => c1696 h h24 h16 h4 h17 h7 h5 t h28)
  exact c457 h h15 h27 h30 h29 h23 h22
theorem c21301 (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c21300 h t _x29 _x20 _x14)
  have h5 : ¬ p false 0 4 := fun t => c18995 h t h1 h3 _x14 h4
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c18613 h t h12 h8 _x29 h10)
  have h14 : ¬ p true 2 3 := fun t => c253 h h0 h6 h12 _x29 t h8
  have h15 : ¬ p false 3 6 := fun t => c18984 h t h11 _x14 h13 h4
  have h16 : ¬ p false 4 5 := fun t => c18898 h h4 h1 h13 _x14 t
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1831 h h5 _x9 h9 h16 h2 t h7 h15)
  exact c306 h h13 h4 h18 h11 _x14 h17
theorem c21302 (_x29 : p true 1 3) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c21300 h t _x29 _x20 _x14)
  have h13 : ¬ p false 0 4 := fun t => c18995 h t h1 h10 _x14 h12
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c21301 h t _x29 _x20 _x14)
  have h16 : ¬ p false 3 6 := fun t => c18987 h t h8 h15 h1 _x14
  have h17 : ¬ p false 2 3 := fun t => c50 h h11 h12 h15 h1 t _x14
  have h18 : ¬ p false 0 2 := fun t => c52 h t h12 h15 h1 h10 _x14
  have h19 : ¬ p false 0 3 := fun t => c19031 h h1 h15 h11 t _x14
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h24 : ¬ p true 1 4 := fun t => c18613 h h19 t h5 _x29 h7
  have h25 : ¬ p true 0 1 := fun t => c163 h h14 t _x29 h20 h5 h7
  have h26 : ¬ p true 1 2 := fun t => c255 h h3 h14 h7 t _x29 h20
  have h27 : ¬ p true 1 6 := fun t => c257 h h3 h14 h7 h21 _x29 t
  have h28 : p true 4 5 := Classical.byContradiction (fun t => c11759 h h24 h26 h9 h14 h25 h27 h22 h23 h20 h6 t h7)
  have h29 : ¬ p true 5 6 := fun t => c17343 h h23 h27 h7 h24 h26 t h2 h22 h28 h6 h5 h14
  have h30 : ¬ p true 2 5 := fun t => c17247 h h23 h26 h24 h27 h28 h2 t h6 h5 h3 h14
  have h31 : ¬ p true 3 5 := fun t => c695 h h3 h23 t h28 h7 h5
  exact c1350 h h25 h26 h24 h27 h9 h30 h31 h29
theorem c21303 (_x40 : p true 4 5) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 2 5 := fun t => c701 h _x25 _x24 _x39 _x36 t _x40
  have h2 : ¬ p true 5 6 := fun t => c681 h _x25 _x24 _x33 _x36 t _x40
  have h3 : ¬ p true 3 5 := fun t => c695 h h0 _x24 t _x40 _x34 _x36
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c19229 h _x29 h2 _x30 _x39 _x26 _x33 _x25 t h1 h3 _x41)
  have h5 : ¬ p true 1 2 := fun t => c237 h _x25 _x24 _x33 t h4 _x41
  have h6 : ¬ p true 0 1 := fun t => c187 h _x24 t h4 _x41 _x34 _x33
  exact c19532 h _x40 h2 h0 h5 _x29 h1 _x24 h6 _x34 _x36 _x30 _x39
theorem c21304 (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1359 h _x22 _x28 _x29 _x30 _x26 t _x40 _x42)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1358 h _x22 _x28 _x29 _x30 _x26 t _x40 _x42)
  exact c711 h h0 _x25 _x34 h1 h2 _x39
theorem c21305 (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 1 2 := fun t => c237 h _x25 _x24 _x33 t _x32 _x41
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21304 h t h1 _x22 _x40 _x26 _x25 _x30 _x39 _x29 _x34)
  have h3 : ¬ p true 2 5 := fun t => c677 h _x25 _x24 _x33 t h2 _x41
  have h4 : ¬ p true 3 5 := fun t => c629 h _x25 _x23 _x33 t h2 _x41
  exact c18873 h _x24 _x40 h0 _x26 _x34 _x29 _x33 _x25 _x32 h3 h4 _x41
theorem c21306 (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 4 5 := fun t => c21303 h t _x26 _x33 _x25 _x30 _x24 _x39 _x29 _x36 _x41 _x34
  have h1 : ¬ p true 1 6 := fun t => c21305 h t _x22 h0 _x26 _x23 _x33 _x25 _x30 _x24 _x39 _x29 _x41 _x34
  have h2 : ¬ p true 2 5 := fun t => c14421 h t _x22 h1 _x39 _x30 _x25 _x34 _x26 _x41 _x24 _x36 _x29
  have h3 : ¬ p true 5 6 := fun t => c14422 h t h2 _x22 h1 _x33 _x30 _x25 _x34 _x26 _x24 _x36 _x29
  exact c19574 h h1 _x26 _x25 _x29 _x41 h2 h3 _x23 _x24 _x22 _x34 _x36 _x30 _x39
theorem c21307 (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1338 h _x28 _x29 _x30 _x32 _x26 t _x40 _x42)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1339 h _x28 _x29 _x30 _x32 _x26 t _x40 _x42)
  exact c649 h _x25 _x23 h1 h0 _x39 _x41
theorem c21308 (_x26 : ¬ p true 0 5) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h1 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h6 : ¬ p true 4 5 := fun t => c21303 h t _x26 _x33 _x25 _x30 _x24 _x39 h0 h2 h3 h4
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c21306 h t _x26 _x23 _x33 _x25 _x30 _x24 _x39 h0 h2 h3 h4)
  have h8 : ¬ p true 1 6 := fun t => c20116 h t _x14 _x24 h5 _x33 _x1 h7 h4 _x39
  have h9 : ¬ p true 1 2 := fun t => c149 h _x24 h7 t h4 h3 _x39
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21307 h t h9 h8 h6 _x26 _x23 _x25 _x30 _x39 h0 h3)
  have h11 : ¬ p true 2 5 := fun t => c677 h _x25 _x24 _x33 t h10 h3
  have h12 : ¬ p true 3 5 := fun t => c629 h _x25 _x23 _x33 t h10 h3
  exact c1341 h h9 h0 _x30 h8 _x26 h11 h12 h6
theorem c21309 (_x22 : p true 0 1) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h3 : ¬ p false 3 6 := fun t => c18987 h t h2 _x9 h1 _x14
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h8 : ¬ p true 1 6 := fun t => c20116 h t _x14 _x24 h2 _x33 _x1 _x22 h7 h4
  have h9 : ¬ p false 1 6 := fun t => c16734 h h1 t _x23 h2 _x24 _x9 _x26 h4 h6 h5 _x17 h0 _x14 _x22
  exact c11 h h9 h8
theorem c21310 (_x23 : p true 0 2) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h2 : ¬ p false 3 6 := fun t => c18987 h t h1 _x9 h0 _x14
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h5 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c21308 h t _x23 _x33 _x25 _x30 _x24 h3 _x1 _x20 _x14)
  have h10 : ¬ p true 3 5 := fun t => c713 h h9 _x25 h8 h6 h3 t
  have h11 : ¬ p true 4 5 := fun t => c699 h h9 _x24 h3 h6 h8 t
  have h12 : ¬ p true 2 5 := fun t => c729 h h9 _x25 h7 h3 _x33 t
  have h13 : ¬ p true 5 6 := fun t => c673 h h9 _x24 _x33 h8 h7 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h15 : ¬ p true 0 1 := fun t => c21309 h t h14 h9 _x23 _x33 _x24 _x9 _x1 _x20 _x14
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c1342 h h15 h4 _x30 t h12 h10 h11 h13)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c1357 h h15 t h4 _x30 h12 h10 h11 h13)
  exact c237 h _x25 _x24 _x33 h17 h16 h7
theorem c21311 (_x2 : p false 0 2) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h7 : ¬ p false 4 5 := fun t => c40 h _x2 _x1 h3 h0 t _x14
  have h8 : ¬ p false 3 5 := fun t => c52 h _x2 _x1 _x9 h0 t _x14
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  exact c695 h h1 _x24 h10 h9 h6 h5
theorem c21312 (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 0 2 := fun t => c21311 h t h1 _x9 _x1 _x20 _x14
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h4 : ¬ p false 3 6 := fun t => c18987 h t h3 _x9 h0 _x14
  have h5 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h8 : ¬ p false 0 4 := fun t => c21224 h t _x12 h6 _x14
  have h9 : ¬ p false 0 5 := fun t => c50 h t _x1 _x9 h0 _x12 _x14
  have h10 : ¬ p false 1 6 := fun t => c834 h t _x9 h0 _x12 _x14 h3
  exact c1116 h h2 _x3 h8 h9 h10 h7 h4 _x20
theorem c21313 (_x4 : p false 0 4) (_x23 : p true 0 2) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h5 : ¬ p false 3 5 := fun t => c18995 h _x4 h0 t _x14 _x1
  have h6 : ¬ p false 0 5 := fun t => c19000 h h0 t _x4 _x14 h2
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  exact c643 h h8 _x23 h4 h3 _x39 h7
theorem c21314 (_x26 : p true 0 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 2 5 := fun t => c729 h _x26 _x25 _x41 _x39 _x33 t
  have h1 : ¬ p true 5 6 := fun t => c673 h _x26 _x24 _x33 _x34 _x41 t
  exact c1352 h _x22 _x28 _x29 _x32 h0 _x38 _x40 h1
theorem c21315 (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h3 : ¬ p false 3 6 := fun t => c18987 h t h2 _x9 h0 _x14
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h6 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : ¬ p false 0 2 := fun t => c21311 h t h10 _x9 _x1 _x20 _x14
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 2 3 := fun t => c21312 h t _x3 _x9 _x1 _x20 _x14
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p false 0 4 := fun t => c21313 h t h12 h4 _x1 _x20 _x14
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c21310 h h12 h14 h16 t h10 _x9 _x1 _x20 _x14)
  have h18 : ¬ p true 0 1 := fun t => c169 h h10 t h17 h9 h7 h4
  have h19 : ¬ p true 1 6 := fun t => c213 h h10 h12 h9 h17 t h4
  have h20 : ¬ p true 1 2 := fun t => c197 h h10 h12 t h17 h8 h4
  have h21 : ¬ p true 4 5 := fun t => c18256 h h10 h18 h8 h5 h4 h19 h12 h16 h9 h7 t
  have h22 : ¬ p true 3 5 := fun t => c20163 h h8 h21 h16 h10 h5 t h12 h18 h9 h17 h4
  have h23 : ¬ p true 0 5 := fun t => c21314 h t h22 h21 h20 h19 h18 h16 h14 h10 h4 h5 h8 h9
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c20053 h h21 h5 h23 t h19 h20 h18 h16 h1 h9 h4)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c21244 h h5 h19 h23 t h22 h9 h14 h4 h8 h12 h21 h10)
  exact c677 h h16 h10 h14 h25 h24 h8
theorem c21316 (_x9 : p false 1 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : ¬ p true 1 5 := fun t => c19482 h t
  have h5 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h11 : ¬ p false 3 6 := fun t => c18987 h t h10 _x9 h1 _x14
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c21315 h t _x9 _x1 _x20 _x14)
  have h14 : ¬ p false 0 5 := fun t => c19031 h h1 _x9 t h13 _x14
  have h15 : ¬ p false 4 5 := fun t => c18898 h _x1 h1 h13 _x14 t
  have h16 : ¬ p false 0 2 := fun t => c100 h h13 t _x14 h0 _x9 h1
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h20 : ¬ p true 3 5 := fun t => c643 h h17 h19 h9 h8 h12 t
  have h21 : ¬ p false 1 6 := fun t => c17364 h h1 _x9 t h13 h10 h19 h18 _x14 h8
  have h22 : ¬ p true 2 3 := fun t => c631 h h17 h19 t h12 h8 h18
  have h23 : ¬ p true 0 3 := fun t => c699 h h17 t h12 h6 h9 h18
  have h24 : ¬ p true 1 2 := fun t => c13294 h h3 h22 h18 h17 h2 t h20 h16 h7 h23 h4 h10 h8
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h26 : ¬ p true 0 1 := fun t => c419 h h17 t h25 h6 h9 h18
  have h27 : ¬ p true 1 4 := fun t => c459 h h17 h19 h6 h25 t h18
  exact c1261 h h26 h24 h27 h4 h23 h22 h3 h20
theorem c21317 (_x3 : p false 0 3) (_x26 : p true 0 5) (_x39 : p true 3 6) (_x4 : ¬ p false 0 4) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : ¬ p false 1 4 := fun t => c21316 h t _x1 _x20 _x14
  have h3 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h4 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h7 : ¬ p false 3 6 := fun t => c18984 h t h6 _x14 _x3 _x1
  have h8 : ¬ p false 4 5 := fun t => c18898 h _x1 h0 _x3 _x14 t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c1831 h _x4 h2 h4 h8 h1 t h3 h7)
  have h11 : ¬ p true 2 3 := fun t => c631 h _x26 _x23 t _x39 h5 h9
  have h12 : ¬ p false 2 3 := fun t => c306 h _x3 _x1 h10 h6 _x14 t
  exact c12 h h12 h11
theorem c21318 (_x26 : p true 0 5) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : ¬ p false 0 4 := fun t => c21232 h t h2 h3 _x14
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p false 1 4 := fun t => c21316 h t _x1 _x20 _x14
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h13 : ¬ p false 0 3 := fun t => c21317 h t _x26 _x39 h4 _x23 _x1 _x20 _x14
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c699 h _x26 h14 _x39 h9 h11 t
  have h16 : ¬ p true 0 1 := fun t => c169 h h14 t h7 h11 h9 _x39
  have h17 : ¬ p true 1 6 := fun t => c213 h h14 _x23 h11 h7 t _x39
  have h18 : ¬ p true 1 2 := fun t => c197 h h14 _x23 t h7 h10 _x39
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : ¬ p true 2 3 := fun t => c21314 h _x26 _x38 h15 h18 h17 h16 h5 t h14 _x39 h1 h10 h11
  have h22 : ¬ p false 2 3 := fun t => c18986 h t h12 h20 h0 h19
  exact c12 h h22 h21
theorem c21319 (_x24 : p true 0 3) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : ¬ p true 0 1 := fun t => c169 h _x24 t _x30 _x34 _x36 _x39
  have h2 : ¬ p true 1 6 := fun t => c213 h _x24 _x23 _x34 _x30 t _x39
  have h3 : ¬ p true 1 2 := fun t => c197 h _x24 _x23 t _x30 _x41 _x39
  have h4 : ¬ p true 4 5 := fun t => c18256 h _x24 h1 _x41 _x29 _x39 h2 _x23 _x25 _x34 _x36 t
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c20053 h h4 _x29 _x26 t h2 h3 h1 _x25 h0 _x34 _x39)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c1356 h h1 h3 _x29 h2 _x26 t _x38 h4)
  exact c705 h _x25 _x24 _x39 h5 h6 _x34
theorem c21320 (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : ¬ p false 0 4 := fun t => c21232 h t h4 h5 _x14
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c21316 h t _x1 _x20 _x14
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h16 : ¬ p true 0 5 := fun t => c21318 h t _x39 _x38 _x23 _x1 _x20 _x14
  have h17 : ¬ p true 0 3 := fun t => c21319 h t h16 _x39 h7 _x38 _x23 h9 h3 h11 h13 h14
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c18984 h t h15 _x14 h18 _x1
  have h20 : ¬ p false 4 5 := fun t => c18898 h _x1 h0 h18 _x14 t
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1831 h h6 h8 h12 h20 h1 t h10 h19)
  have h23 : ¬ p false 2 3 := fun t => c306 h h18 _x1 h22 h15 _x14 t
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h25 : ¬ p true 2 5 := fun t => c723 h h2 h7 h21 t h24 _x39
  have h26 : ¬ p true 0 1 := fun t => c167 h h2 t h9 h14 h24 _x39
  have h27 : ¬ p true 1 6 := fun t => c209 h h7 _x23 h24 _x39 t h9
  have h28 : ¬ p true 1 2 := fun t => c251 h h2 h7 h9 t h24 _x39
  have h29 : ¬ p true 5 6 := fun t => c633 h h7 _x23 h24 _x39 t h21
  exact c1355 h h26 h28 h3 h27 h16 h25 _x38 h29
theorem c21321 (_x26 : ¬ p true 0 5) (_x18 : p false 3 6) (_x38 : ¬ p true 3 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h3 : ¬ p false 0 3 := fun t => c18984 h _x18 h2 _x14 t _x1
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : ¬ p false 0 4 := fun t => c21232 h t h6 h7 _x14
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p false 1 4 := fun t => c21316 h t _x1 _x20 _x14
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h17 : ¬ p false 2 3 := fun t => c18897 h _x18 h2 _x1 t h16
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c235 h h1 h4 h18 t h11 h14
  have h20 : ¬ p true 0 1 := fun t => c175 h h4 t h11 h14 h13 h18
  have h21 : ¬ p true 1 6 := fun t => c239 h h1 h4 h18 h15 h11 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 4 5 := fun t => c18957 h _x18 h0 h22 t _x14
  have h24 : ¬ p true 5 6 := fun t => c14300 h _x18 _x14 h22 _x1 h4 h16 h9 t h13 h0
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c1355 h h20 h19 h5 h21 _x26 t _x38 h24)
  exact c675 h h1 h4 h18 h26 h25 h14
theorem c21322 (_x40 : p true 4 5) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x30 : p true 1 4) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h6 : ¬ p true 2 3 := fun t => c679 h _x26 _x24 t h2 h4 _x40
  have h7 : ¬ p true 1 6 := fun t => c459 h _x26 _x23 h2 t _x30 _x40
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  exact c19112 h h0 _x18 _x14 h5 _x17 h3 h9 h8
theorem c21323 (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p false 1 4 := fun t => c21316 h t _x1 _x20 _x14
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h13 : ¬ p false 0 4 := fun t => c21232 h t h7 h12 _x14
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c21320 h t _x38 _x23 _x1 _x20 _x14
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c18984 h h16 h11 _x14 t _x1
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c21321 h t h16 _x38 _x1 _x20 _x14)
  have h20 : ¬ p true 4 5 := fun t => c21322 h t h19 h18 h16 h12 _x23 h5 _x20 _x14
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c18957 h h16 h0 t h21 _x14
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : ¬ p true 2 3 := fun t => c239 h h1 h18 t h10 h5 h23
  have h25 : ¬ p true 5 6 := fun t => c445 h h19 _x23 h10 h5 h23 t
  have h26 : ¬ p true 2 5 := fun t => c473 h h19 h14 h5 h23 h9 t
  exact c1687 h h6 h24 h2 h15 h3 h26 h20 h25
theorem c21324 (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c21323 h t _x23 _x1 _x20 _x14)
  have h6 : ¬ p false 1 4 := fun t => c21316 h t _x1 _x20 _x14
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h16 : ¬ p false 0 3 := fun t => c18984 h h15 h14 _x14 t _x1
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c16831 h h11 _x23 t h15 h17 h9 h5 h4 h0 _x14
  have h19 : ¬ p true 5 6 := fun t => c645 h h17 _x23 h13 h12 t h5
  have h20 : ¬ p true 2 5 := fun t => c691 h h4 h17 h5 t h13 h12
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c1687 h h8 t h1 _x39 h2 h20 h18 h19)
  have h23 : ¬ p false 1 6 := fun t => c18957 h h15 h3 t h21 _x14
  have h24 : ¬ p true 1 6 := fun t => c239 h h4 h17 h22 h13 h7 t
  exact c11 h h23 h24
theorem c21325 (_x23 : p true 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 1 4 := fun t => c21316 h t _x1 _x20 _x14
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c21323 h t _x23 _x1 _x20 _x14)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c21324 h t _x23 _x1 _x20 _x14)
  have h12 : ¬ p false 0 4 := fun t => c21313 h t _x23 h11 _x1 _x20 _x14
  have h13 : ¬ p true 4 5 := fun t => c639 h h0 _x23 h9 t h10 h11
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19996 h h10 _x1 h5 h12 t _x14 h14 h0 h9 h3 h11)
  have h16 : ¬ p false 0 3 := fun t => c18898 h _x1 h1 t _x14 h15
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c169 h h17 t h3 h9 h7 h11
  exact c20163 h h8 h13 h14 h17 h4 h10 _x23 h18 h9 h3 h11
theorem c21326 (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p false 2 4 := fun t => c21285 h t _x20 _x14
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h10 : ¬ p false 1 4 := fun t => c21316 h t _x1 _x20 _x14
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c21325 h t _x1 _x20 _x14
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c21199 h h13 t _x14
  have h15 : ¬ p false 4 5 := fun t => c40 h h13 _x1 h4 h0 t _x14
  have h16 : ¬ p false 3 6 := fun t => c284 h h13 _x1 h4 t h9 _x14
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1831 h h14 h10 h7 h15 h1 t h5 h16)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h21 : ¬ p false 0 3 := fun t => c336 h t h13 _x14 h9 h19 h4
  have h22 : ¬ p true 3 5 := fun t => c19996 h t _x1 h4 h14 h15 _x14 h17 h2 h8 h11 h20
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h25 : ¬ p true 0 1 := fun t => c169 h h23 t h11 h8 h6 h20
  have h26 : ¬ p true 1 2 := fun t => c249 h h17 h23 h20 h6 t h11
  have h27 : ¬ p true 0 5 := fun t => c699 h t h23 h20 h6 h8 h18
  have h28 : ¬ p true 2 5 := fun t => c701 h h17 h23 h20 h6 t h18
  have h29 : ¬ p false 2 3 := fun t => c308 h h13 _x1 h19 h9 h24 t
  have h30 : p true 2 3 := Classical.byContradiction (fun t => c12 h h29 t)
  have h31 : ¬ p true 1 6 := fun t => c239 h h2 h23 h30 h8 h11 t
  have h32 : ¬ p true 5 6 := fun t => c681 h h17 h23 h30 h6 t h18
  exact c1355 h h25 h26 h3 h31 h27 h28 h22 h32
theorem c21327 (_x24 : p true 0 3) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 1 3 := fun t => c21302 h t _x20 _x14
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 2 6 := fun t => c21299 h t _x20 _x14
  have h5 : ¬ p false 0 1 := fun t => c21326 h t _x20 _x14
  have h6 : ¬ p false 0 2 := fun t => c17382 h _x40 t h4 h0 h3 h5
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c21277 h t _x14)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21256 h t _x14)
  have h13 : ¬ p true 1 4 := fun t => c169 h _x24 h8 t h11 h9 _x39
  have h14 : ¬ p true 0 5 := fun t => c699 h t _x24 _x39 h9 h11 _x40
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : ¬ p true 2 3 := fun t => c21303 h _x40 h14 t h7 h13 _x24 _x39 h2 h9 h10 h11
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h18 : ¬ p false 3 6 := fun t => c18987 h t h12 h15 h1 _x14
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : ¬ p false 1 6 := fun t => c834 h t h15 h1 h19 _x14 h12
  exact c20907 h _x14 h4 h19 h20 _x20 h18 h15 h6 h17
end A5.SevenCert
