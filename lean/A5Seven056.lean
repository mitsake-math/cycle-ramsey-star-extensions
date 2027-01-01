import A5Seven055
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c12169 (_x26 : p true 0 5) (_x30 : p true 1 4) (_x19 : p false 4 5) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 5 6 := fun t => c389 h _x25 _x22 _x28 _x35 t _x41
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 1 6 := fun t => c487 h _x26 _x25 _x41 t _x28 _x35
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c814 h h4 h2 _x17 _x19 t h0
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  exact c12168 h h6 h3 _x27 _x26 _x30 _x33 h1 _x36 _x35 _x22 _x28 _x29
theorem c12170 (_x40 : ¬ p true 4 5) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 0 4 := fun t => c12164 h t _x14 _x10 _x1 _x20 _x7 _x29 _x27
  have h6 : ¬ p true 2 3 := fun t => c12166 h t h5 h4 h3 h2 _x10 h1 h0 _x7 _x29 _x27
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h9 : ¬ p true 5 6 := fun t => c389 h h8 h1 h7 h4 t h0
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p true 2 6 := fun t => c409 h h8 h1 h11 h4 t h0
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h17 : ¬ p false 1 4 := fun t => c800 h t h14 h3 h13 h10 h16
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 0 5 := fun t => c12169 h t h18 h16 h6 h12 h8 h4 h2 h1 h0 h7 _x29 _x27
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c740 h h15 h20 h16 t h3 h13
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : ¬ p true 3 5 := fun t => c31 h h8 h1 h7 h4 t h22
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c10547 h _x40 h23 h22 h9 h1 h8 h10 h0 h18 h7 h3 t h15 h19)
  have h25 : ¬ p true 0 3 := fun t => c61 h t h1 h11 h4 h24 h22
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h25)
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c1755 h h25 _x29 h6 h23 _x27 t h12 h9)
  have h28 : ¬ p false 2 4 := fun t => c694 h h15 h26 h2 h16 t h13
  have h29 : ¬ p true 0 2 := fun t => c453 h h8 t h4 h11 h27 h0
  have h30 : p false 1 6 := Classical.byContradiction (fun t => c1275 h _x1 _x7 _x10 t h5 h28 h21 _x20)
  have h31 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h29)
  exact c338 h h20 h31 h13 h30 h14 h2
theorem c12171 (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c12143 h t _x32 _x42 _x36 _x40 _x33 _x35 _x22 _x28 _x29 _x27)
  have h3 : ¬ p true 3 4 := fun t => c31 h _x25 _x22 _x28 _x35 h2 t
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c1760 h t _x29 _x33 h3 _x27 _x32 _x36 _x42)
  have h5 : ¬ p true 1 4 := fun t => c129 h _x25 h4 h2 _x35 _x28 t
  have h6 : ¬ p true 2 4 := fun t => c29 h h4 _x22 _x28 t _x40 h2
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  exact c826 h h1 h7 h8 _x12 _x17 h0
theorem c12173 (_x16 : p false 3 4) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c740 h _x6 _x5 t _x16 _x12 _x15
  have h1 : ¬ p false 2 4 := fun t => c736 h _x6 _x5 _x17 _x16 t _x15
  exact c6874 h _x12 _x2 _x4 _x7 _x8 h1 _x5 _x10 _x16 _x15 h0 _x21
theorem c12174 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p false 0 4 := fun t => c12164 h t _x14 _x10 _x1 _x20 _x7 _x29 _x27
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c409 h h10 h3 h2 h8 t h4
  have h12 : ¬ p true 5 6 := fun t => c389 h h10 h3 h5 h8 t h4
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : ¬ p true 2 3 := fun t => c12166 h t h9 h8 h0 h1 _x10 h3 h4 _x7 _x29 _x27
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c12170 h t _x14 _x10 _x1 _x20 _x7 _x29 _x27)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c12171 h t h16 h15 h12 h11 h10 h8 h0 h1 h3 h5 _x29 _x27)
  have h18 : ¬ p true 0 2 := fun t => c425 h t h3 h17 h4 h16 h8
  have h19 : ¬ p true 0 5 := fun t => c487 h t h10 h4 h17 h5 h8
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h22 : ¬ p false 1 6 := fun t => c338 h h21 h20 h13 t h6 h1
  have h23 : ¬ p false 3 4 := fun t => c12173 h t h21 h20 h14 h13 h9 h0 h1 _x10 _x7 h6 h7
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c1273 h _x1 _x7 _x10 h22 h9 h23 t _x20)
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c1275 h _x1 _x7 _x10 h22 h9 t h23 _x20)
  have h27 : ¬ p true 0 3 := fun t => c33 h t h3 h5 h8 h16 h24
  have h28 : ¬ p false 0 3 := fun t => c694 h h7 t h1 h25 h26 h13
  exact c3 h h28 h27
theorem c12175 (_x33 : p true 2 3) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c718 h _x6 _x4 t _x17 _x14 _x15
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : ¬ p false 4 5 := fun t => c724 h _x6 _x4 t _x17 _x12 _x15
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 5 6 := fun t => c745 h h3 h6 _x33 h1 h5 t
  have h8 : ¬ p false 1 6 := fun t => c12121 h t h1 _x14 _x4 _x33 _x17 h3 h4 _x8 _x6
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c1272 h _x1 _x7 _x10 h8 t h0 h2 _x20)
  exact c706 h _x6 _x4 h10 _x12 _x17 h9
theorem c12176 (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c12174 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p true 2 3 := fun t => c12175 h t h5 _x4 h4 h3 h2 _x10 _x1 _x20 _x7 h1 h0
  have h7 : ¬ p false 4 5 := fun t => c724 h h0 _x4 t h2 h3 h5
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c718 h h0 _x4 t h2 h4 h5
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p false 0 5 := fun t => c12160 h _x36 h8 h6 t _x4 _x35 _x10 _x1 _x20 _x7 _x29 _x27
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p false 1 6 := fun t => c12144 h t h8 h6 h16 _x4 _x35 h3 h11 h12 h13 h14 _x29 _x27
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c1272 h _x1 _x7 _x10 h17 t h9 h7 _x20)
  have h20 : ¬ p true 3 6 := fun t => c771 h h18 h14 _x35 h8 h10 t
  have h21 : ¬ p false 3 6 := fun t => c710 h h0 _x4 h19 h4 h2 t
  exact c18 h h21 h20
theorem c12177 (_x42 : p true 5 6) (_x26 : p true 0 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c385 h _x26 _x22 _x28 t _x41 _x42
  have h1 : ¬ p true 3 6 := fun t => c517 h _x26 _x22 _x30 _x37 t _x42
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c710 h _x6 _x4 h2 _x14 _x17 h3
theorem c12178 (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c12174 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p true 2 3 := fun t => c12175 h t h5 _x4 h4 h3 h2 _x10 _x1 _x20 _x7 h1 h0
  have h7 : ¬ p false 4 5 := fun t => c724 h h0 _x4 t h2 h3 h5
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c718 h h0 _x4 t h2 h4 h5
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p false 1 4 := fun t => c252 h h0 _x4 t h1 h3 h5
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : ¬ p true 5 6 := fun t => c12177 h t _x26 h10 h12 _x4 h4 h2 h14 h15 h16 h0
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c706 h h0 _x4 t h3 h2 h18
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1272 h _x1 _x7 _x10 t h19 h9 h7 _x20)
  have h22 : ¬ p true 3 5 := fun t => c27 h _x26 h14 h16 h20 h10 t
  have h23 : ¬ p true 0 3 := fun t => c125 h _x26 t h10 h20 h16 h13
  have h24 : ¬ p false 0 2 := fun t => c334 h h0 t h4 h2 h1 h21
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c1755 h h23 _x29 h6 h22 _x27 t _x36 h17)
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c2 h h24 t)
  exact c439 h _x26 h26 h16 h25 h15 h8
theorem c12179 (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c12174 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 1 4 := fun t => c252 h h7 _x4 t h6 h1 h8
  have h10 : ¬ p false 3 4 := fun t => c718 h h7 _x4 t h2 h0 h8
  have h11 : ¬ p false 4 5 := fun t => c724 h h7 _x4 t h2 h1 h8
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : ¬ p true 2 3 := fun t => c12175 h t h8 _x4 h0 h1 h2 _x10 _x1 _x20 _x7 h6 h7
  have h15 : ¬ p true 2 5 := fun t => c12176 h t _x36 _x4 _x10 _x1 _x20 _x7 _x29 _x27
  have h16 : ¬ p true 0 5 := fun t => c12178 h t _x36 _x4 _x10 _x1 _x20 _x7 _x29 _x27
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c376 h h7 h17 h0 h1 h6 t
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c1272 h _x1 _x7 _x10 h18 t h10 h11 _x20)
  have h20 : ¬ p false 5 6 := fun t => c706 h h7 _x4 h19 h1 h2 t
  have h21 : ¬ p false 3 6 := fun t => c710 h h7 _x4 h19 h0 h2 t
  have h22 : ¬ p true 0 3 := fun t => c10827 h _x4 t h8 h12 h4 h1 h2 h0 h19 h7
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h25 : ¬ p true 0 4 := fun t => c535 h t h4 h3 h23 h24 h13
  have h26 : ¬ p true 2 4 := fun t => c757 h h3 h5 t h13 h24 h23
  exact c937 h h22 h25 h16 _x27 h14 h26 h15 _x36
theorem c12180 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 1 4 := fun t => c132 h _x5 _x4 t h2 _x12 _x14
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c847 h h0 h4 h1 _x36 _x33 t
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 5 6 := fun t => c714 h _x6 _x4 _x16 _x12 _x14 t
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c1372 h _x1 _x7 h3 _x10 _x15 t _x20 h7)
  have h10 : ¬ p false 4 5 := fun t => c722 h _x6 _x4 t _x14 _x12 h9
  have h11 : ¬ p false 2 4 := fun t => c732 h _x6 _x5 _x14 t _x16 h9
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c3925 h _x29 h0 _x36 h12 h13 t h4 h5 _x32 h1 h8 h6)
  exact c751 h h0 h6 _x33 h14 h1 h12
theorem c12181 (_x33 : p true 2 3) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c12174 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c12179 h t _x4 _x10 _x1 _x20 _x7 _x29 _x27)
  have h8 : ¬ p false 1 6 := fun t => c12123 h t h7 h6 _x4 h5 h4 h3 h2 h1 h0
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c12103 h _x4 t _x33 h5 h4 _x1 h2 _x7 _x29 _x27)
  have h12 : ¬ p false 2 6 := fun t => c12175 h _x33 t _x4 h6 h10 h5 _x10 _x1 _x20 _x7 h1 h0
  have h13 : ¬ p false 1 4 := fun t => c132 h h11 _x4 t h1 h10 h6
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c847 h h4 h14 h2 h7 _x33 t
  have h16 : ¬ p true 0 3 := fun t => c175 h t h3 h14 h2 h7 _x33
  have h17 : ¬ p false 3 4 := fun t => c12180 h t h12 h11 _x33 h9 h7 _x4 h6 h10 _x10 _x1 _x20 _x7 _x29 h0
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c837 h h4 h14 h18 _x33 h7 t
  have h20 : ¬ p true 4 5 := fun t => c861 h h9 h4 t h18 _x33 h7
  have h21 : ¬ p true 0 4 := fun t => c179 h t h3 h9 h7 _x33 h18
  have h22 : ¬ p true 2 5 := fun t => c851 h h9 h4 t _x33 h18 h2
  have h23 : ¬ p true 0 2 := fun t => c189 h t h3 h9 h2 h18 _x33
  exact c1087 h h23 h16 h21 _x27 h22 h15 h20 h19
theorem c12182 (_x16 : p false 3 4) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 4 5 := fun t => c391 h _x26 h2 h0 _x36 _x41 t
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c722 h _x6 _x4 h4 _x14 _x12 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c369 h _x26 t h6 _x36 h0 h1
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p true 3 5 := fun t => c12058 h _x36 _x26 _x14 _x12 _x4 t h2 _x41 h0 _x6
  have h10 : ¬ p true 0 4 := fun t => c489 h _x26 t _x41 _x36 h0 h1
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p false 5 6 := fun t => c714 h _x6 _x4 _x16 _x12 _x14 t
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7073 h _x6 _x16 _x12 _x1 t _x10 _x7 h4 _x4 h8 _x14 h5)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : ¬ p false 0 2 := fun t => c102 h _x4 t _x14 _x17 h11 h13
  have h16 : ¬ p true 2 4 := fun t => c385 h _x26 h2 h0 t _x41 h14
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c1661 h h7 _x29 _x33 h9 h10 t h16 h3)
  exact c463 h _x26 h17 _x36 _x41 h18 h1
theorem c12183 (_x42 : p true 5 6) (_x37 : p true 3 4) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 1 4 := fun t => c12177 h _x42 _x26 _x37 t _x4 _x14 _x17 _x22 _x41 _x28 _x6
  have h1 : ¬ p true 2 4 := fun t => c385 h _x26 _x22 _x28 t _x41 _x42
  exact c1661 h _x24 _x29 _x33 _x38 _x25 h0 h1 _x40
theorem c12184 (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 4 := fun t => c489 h _x26 t _x41 _x36 h2 h0
  have h6 : ¬ p true 4 5 := fun t => c391 h _x26 h1 h2 _x36 _x41 t
  have h7 : ¬ p true 3 5 := fun t => c12058 h _x36 _x26 _x14 _x12 _x4 t h1 _x41 h2 h4
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : ¬ p true 2 5 := fun t => c12142 h h6 _x33 _x26 _x4 t _x12 _x17 h0 h1 _x41 h2 _x29 _x27
  have h10 : ¬ p false 3 6 := fun t => c722 h h4 _x4 h8 _x14 _x12 t
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c369 h _x26 t h11 _x36 h2 h0
  have h13 : ¬ p false 3 4 := fun t => c12182 h t _x26 _x33 _x36 _x4 _x14 _x12 _x17 _x10 _x1 _x41 _x7 _x29 h4
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c12183 h t h14 h12 h7 h6 h5 _x26 _x33 _x4 _x14 _x17 h1 _x41 h2 _x29 h4
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c1087 h t h12 h5 _x27 h9 h7 h6 h15)
  have h18 : ¬ p false 1 4 := fun t => c586 h h4 _x4 t h3 _x17 h16
  have h19 : ¬ p true 1 4 := fun t => c463 h _x26 h17 _x36 _x41 t h0
  exact c9 h h18 h19
theorem c12185 (_x37 : ¬ p true 3 4) (_x26 : ¬ p true 0 5) (_x33 : ¬ p true 2 3) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p false 1 4 := fun t => c132 h h1 _x4 t h0 _x12 _x14
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p false 1 6 := fun t => c12123 h t _x36 _x14 _x4 _x17 h6 h5 h4 h0 _x6
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 2 6 := fun t => c718 h _x6 _x4 h10 _x17 _x14 t
  have h12 : ¬ p false 5 6 := fun t => c714 h _x6 _x4 h10 _x12 _x14 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c1372 h _x1 _x7 h2 _x10 h11 t _x20 h12)
  have h15 : ¬ p false 4 5 := fun t => c722 h _x6 _x4 t _x14 _x12 h14
  have h16 : ¬ p false 2 4 := fun t => c732 h _x6 h1 _x14 t h10 h14
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : ¬ p true 0 2 := fun t => c413 h t h5 h6 h17 h4 _x36
  have h20 : ¬ p true 0 4 := fun t => c393 h t h5 h9 _x36 h13 h17
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c3887 h _x36 _x37 h9 _x29 h18 h6 h17 t _x33 h3 h8 h13)
  exact c12162 h h21 h18 h19 _x26 h20 _x36 h17 _x33 h6 h4 h9 _x29
theorem c12186 (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x9 : ¬ p false 1 4) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 0 3 := fun t => c153 h t h1 h2 _x36 h0 _x37
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p false 2 6 := fun t => c724 h h6 _x4 h7 _x17 _x12 t
  have h9 : ¬ p false 3 6 := fun t => c722 h h6 _x4 h7 _x14 _x12 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c1372 h _x1 _x7 _x9 _x10 h8 h9 _x20 t)
  have h12 : ¬ p true 2 5 := fun t => c841 h h5 h4 _x37 h10 _x36 t
  have h13 : ¬ p true 0 4 := fun t => c151 h t h1 h2 _x36 h10 _x37
  have h14 : ¬ p true 0 2 := fun t => c173 h t h1 h4 _x37 h10 _x36
  have h15 : ¬ p false 2 4 := fun t => c706 h h6 _x4 t _x12 _x17 h11
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c11665 h t h12 h13 h14 h3 _x37 _x36 h0 h2 _x40 _x27)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  exact c757 h h5 h2 h17 _x37 h10 h16
theorem c12187 (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c12174 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c12179 h t _x4 _x10 _x1 _x20 _x7 _x29 _x27)
  have h10 : ¬ p true 2 3 := fun t => c12181 h t _x4 _x10 _x1 _x20 _x7 _x29 _x27
  have h11 : ¬ p true 0 5 := fun t => c12184 h t h10 h9 _x4 h0 h1 h2 _x10 _x1 h5 _x7 _x29 _x27
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c132 h h12 _x4 t h7 h1 h0
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c12185 h t h11 h10 h9 _x4 h0 h1 h2 _x10 _x1 _x20 _x7 _x29 h8)
  have h15 : ¬ p true 3 5 := fun t => c783 h h3 h6 h9 h5 h14 t
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c12186 h t h14 h13 h9 _x4 h0 h1 h2 _x10 _x1 _x20 _x7 _x27)
  have h17 : ¬ p true 0 2 := fun t => c413 h t h4 h3 h16 h5 h9
  have h18 : ¬ p true 3 6 := fun t => c779 h h3 h6 h9 t h14 h16
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c989 h h17 t h11 _x27 _x29 h10 h15 h18)
  have h22 : ¬ p false 4 5 := fun t => c722 h h8 _x4 t h0 h1 h20
  have h23 : ¬ p false 2 4 := fun t => c710 h h8 _x4 t h0 h2 h20
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c11853 h t h1 h8 _x1 _x20 h0 h20 h19 h22 _x7 h2 h23)
  have h25 : ¬ p true 5 6 := fun t => c393 h h21 h4 h6 h9 t h16
  have h26 : ¬ p false 5 6 := fun t => c714 h h8 _x4 h24 h1 h0 t
  exact c21 h h26 h25
theorem c12188 (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c145 h _x25 _x22 _x28 _x33 t _x41
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 3 4 := fun t => c141 h _x26 _x25 t _x33 _x28 _x31
  have h5 : ¬ p false 1 6 := fun t => c12106 h t _x14 _x25 _x26 _x33 _x17 _x31 _x22 _x41 _x28 _x29 _x27
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : ¬ p true 0 3 := fun t => c237 h _x25 t _x33 _x28 h7 _x41
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c5050 h _x17 h5 h3 h9 _x12 _x14 h2 t _x36
  have h11 : ¬ p false 4 5 := fun t => c686 h h3 h9 h6 t _x14 h1
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : ¬ p true 2 4 := fun t => c385 h _x26 _x22 _x28 t _x41 h12
  have h15 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 _x31 h12 _x41
  have h16 : ¬ p true 3 5 := fun t => c747 h h7 _x28 _x33 t h13 _x41
  exact c1443 h h15 h14 _x35 _x36 h8 h4 h16 h0
theorem c12189 (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 0 4 := fun t => c12187 h t _x10 _x1 _x20 _x7 _x29 _x27
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c12174 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 2 5 := fun t => c12166 h _x33 h1 t h4 h5 _x10 h7 h8 _x7 _x29 _x27
  have h13 : ¬ p true 3 6 := fun t => c145 h h2 h7 h9 _x33 t h8
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p true 0 5 := fun t => c12188 h t h12 _x33 _x36 h2 h3 h4 h5 h6 h7 h8 h9 _x29 _x27
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c376 h h11 h16 h3 h4 h10 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c237 h h2 t _x33 h9 h18 h8
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c12032 h t h20 h17 h16 h3 h0 h14 h1 _x10 _x1 _x20 _x7 h11
  have h22 : ¬ p false 4 5 := fun t => c12138 h h0 h20 t h3 h14 h1 h16 _x10 _x1 _x20 _x7 h10 h11
  exact c1273 h _x1 _x7 _x10 h17 h1 h21 h22 _x20
theorem c12190 (_x42 : p true 5 6) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 2 4 := fun t => c385 h h0 h2 _x28 t h3 _x42
  have h5 : ¬ p true 0 2 := fun t => c437 h h1 t _x28 _x31 _x42 h3
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h8 : ¬ p false 3 6 := fun t => c638 h _x6 h7 h6 _x19 _x17 t
  have h9 : ¬ p false 5 6 := fun t => c622 h _x6 h7 _x12 _x16 _x19 t
  exact c1118 h _x1 _x3 _x4 _x5 _x11 h8 _x20 h9
theorem c12191 (_x19 : p false 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 0 3 := fun t => c686 h _x6 t _x16 _x19 _x14 _x15
  have h3 : ¬ p false 1 6 := fun t => c806 h t _x8 _x16 _x19 _x14 _x15
  have h4 : ¬ p true 5 6 := fun t => c12190 h t h3 h2 _x19 _x16 _x5 _x4 _x12 _x17 h0 _x1 _x20 h1 _x6
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c622 h _x6 t _x12 _x16 _x19 h5
  have h7 : ¬ p false 1 4 := fun t => c800 h t _x8 _x12 _x15 h5 _x19
  exact c883 h h6 h2 _x4 _x5 _x7 h7 _x10 h3
theorem c12192 (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c210 h _x6 _x2 _x13 _x9 _x8 t
  have h1 : ¬ p false 0 3 := fun t => c230 h _x6 t _x8 _x9 _x13 _x15
  exact c1118 h _x1 h1 _x4 _x5 _x11 h0 _x20 _x21
theorem c12193 (_x38 : p true 3 5) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c545 h t _x22 _x32 _x41 _x40 _x38
  have h1 : ¬ p true 3 6 := fun t => c529 h _x25 _x22 _x31 _x38 t _x41
  exact c1445 h _x23 _x34 _x35 _x36 h0 _x29 _x37 h1
theorem c12194 (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c12193 h t _x32 _x23 _x35 _x34 _x40 _x37 _x36 _x25 _x31 _x22 _x41 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1442 h _x23 _x34 _x35 _x36 _x29 _x37 h0 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c1446 h _x23 _x34 _x35 _x36 t _x29 _x37 h0)
  exact c533 h h2 _x22 _x31 _x40 _x41 h1
theorem c12195 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 2 4 := fun t => c385 h _x26 _x22 _x28 t _x41 _x42
  have h2 : ¬ p true 2 5 := fun t => c389 h _x25 _x22 _x28 t _x42 _x41
  have h3 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 _x31 _x42 _x41
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c334 h _x6 h4 _x14 _x17 h0 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c12194 h h6 h3 _x29 h2 h1 _x40 _x37 _x36 _x25 _x31 _x22 _x41
theorem c12196 (_x2 : p false 0 2) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c334 h _x6 _x2 _x14 _x17 _x8 t
  have h1 : ¬ p false 2 4 := fun t => c634 h _x6 _x2 t _x16 _x17 _x21
  exact c1274 h _x1 _x7 _x10 h0 _x4 h1 _x19 _x20
theorem c12197 (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 2 3 := fun t => c12189 h t _x36 _x10 _x1 _x20 _x7 _x29 _x27
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 0 4 := fun t => c12187 h t _x10 _x1 _x20 _x7 _x29 _x27
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c12174 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h15 : ¬ p false 4 5 := fun t => c12191 h t h14 _x5 h2 h3 h5 h6 h7 _x10 _x1 _x20 _x7 h12 h13
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c12195 h t h16 _x37 h0 _x36 h4 h5 h7 h8 h9 h10 h11 _x29 h13
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 0 2 := fun t => c12196 h t h18 h15 h14 h3 h5 h7 _x10 _x1 _x20 _x7 h12 h13
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c439 h h0 h20 h11 t h10 h16
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c1740 h _x29 h1 _x37 t _x27 h21 _x36 h17)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c1760 h t _x29 h1 _x37 _x27 h21 _x36 h17)
  have h25 : ¬ p false 1 4 := fun t => c838 h h22 t h14 h7 h5 h2
  have h26 : ¬ p true 1 4 := fun t => c77 h h24 h20 h11 t h16 h23
  exact c9 h h25 h26
theorem c12198 (_x42 : p true 5 6) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 0 3 := fun t => c537 h t _x22 _x31 _x42 _x41 _x37
  have h2 : ¬ p true 2 4 := fun t => c385 h _x26 _x22 _x28 t _x41 _x42
  have h3 : ¬ p true 3 6 := fun t => c535 h _x25 _x22 _x31 _x42 t _x37
  have h4 : ¬ p true 2 5 := fun t => c389 h _x25 _x22 _x28 t _x42 _x41
  have h5 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 _x31 _x42 _x41
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c1444 h h5 h2 h4 _x36 h1 _x29 t h3)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h8 : ¬ p true 1 6 := fun t => c543 h _x26 _x22 t _x41 _x37 h6
  have h9 : ¬ p false 1 6 := fun t => c334 h _x6 h7 _x14 _x17 h0 t
  exact c11 h h9 h8
theorem c12199 (_x23 : p true 0 2) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c439 h _x26 _x23 _x28 t _x41 _x40
  have h1 : ¬ p true 3 5 := fun t => c79 h _x25 _x23 _x28 _x31 t _x37
  have h2 : ¬ p true 0 3 := fun t => c81 h t _x23 _x28 _x31 _x40 _x37
  exact c1755 h h2 _x29 _x33 h1 _x27 h0 _x36 _x42
theorem c12200 (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p false 0 3 := fun t => c5050 h _x17 _x11 _x6 t _x12 _x14 _x8 _x21 _x36
  have h2 : ¬ p true 0 3 := fun t => c569 h _x26 t _x37 _x41 h0 _x31
  exact c3 h h1 h2
theorem c12201 (_x5 : ¬ p false 0 5) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c12189 h t _x36 _x10 _x1 _x20 _x7 _x29 _x27
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 0 4 := fun t => c12187 h t _x10 _x1 _x20 _x7 _x29 _x27
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c12174 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c12197 h t _x5 _x36 _x10 _x1 _x20 _x7 _x29 _x27)
  have h15 : ¬ p true 5 6 := fun t => c12198 h t h14 h13 _x36 h3 h4 h6 h7 h8 h9 h10 _x29 h12
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c12200 h t h16 h14 h13 _x36 h4 h5 h6 h7 h9 h11 h12)
  have h18 : ¬ p false 0 2 := fun t => c334 h h12 t h4 h6 h11 h17
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c79 h h3 h19 h10 h7 t h14
  have h21 : ¬ p true 4 5 := fun t => c12199 h h19 t h15 h14 h13 h0 _x36 h3 h7 h9 h10 _x29 _x27
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h23 : ¬ p false 2 4 := fun t => c814 h h17 h11 h6 h22 t h1
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  have h25 : ¬ p true 0 3 := fun t => c125 h h13 t h14 h24 h10 h7
  have h26 : ¬ p true 1 6 := fun t => c449 h h13 h19 h24 h9 t h7
  exact c1755 h h25 _x29 h0 h20 _x27 h26 _x36 h15
theorem c12202 (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c740 h _x6 _x5 t _x16 _x12 _x15
  have h1 : ¬ p false 2 4 := fun t => c736 h _x6 _x5 _x17 _x16 t _x15
  exact c1274 h _x1 _x7 _x10 _x11 _x4 h1 h0 _x20
theorem c12203 (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c12187 h t _x10 _x1 _x20 _x7 _x29 _x27
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c12174 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c12201 h t _x36 _x10 _x1 _x20 _x7 _x29 _x27)
  have h13 : ¬ p false 1 6 := fun t => c376 h h10 h12 h2 h3 h9 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p false 3 4 := fun t => c12202 h t h13 h12 h11 h0 h3 h4 _x10 _x1 _x20 _x7 h10
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c1273 h _x1 _x7 _x10 h13 h0 h15 t _x20)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c1275 h _x1 _x7 _x10 h13 h0 t h15 _x20)
  have h19 : ¬ p false 0 3 := fun t => c694 h h10 t h4 h17 h18 h11
  have h20 : ¬ p false 3 6 := fun t => c738 h h10 h12 h17 h18 h3 t
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : ¬ p true 0 5 := fun t => c569 h t h21 h16 h7 h14 h5
  have h24 : ¬ p true 5 6 := fun t => c537 h h21 h6 h5 t h7 h16
  have h25 : ¬ p true 2 4 := fun t => c149 h h21 h6 h8 t h7 h22
  exact c10846 h h24 h22 h21 h1 h16 _x36 h14 h8 h6 h7 h25 h23
theorem c12204 (_x42 : p true 5 6) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 0 5 := fun t => c489 h t _x25 h2 _x36 h0 h1
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 4 5 := fun t => c393 h _x25 h5 h0 _x36 _x42 t
  have h7 : ¬ p true 2 4 := fun t => c415 h _x25 h5 h1 _x42 _x36 t
  have h8 : ¬ p true 0 2 := fun t => c437 h _x25 t h0 h1 _x42 h2
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h12 : ¬ p false 3 6 := fun t => c732 h _x6 h4 _x14 h10 _x16 t
  have h13 : ¬ p false 1 4 := fun t => c82 h h4 h11 _x12 _x8 t h9
  have h14 : ¬ p false 5 6 := fun t => c622 h _x6 h11 _x12 _x16 h9 t
  exact c1372 h _x1 _x7 h13 _x10 _x15 h12 _x20 h14
theorem c12205 (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 0 2 := fun t => c12196 h t _x21 _x19 _x16 _x4 _x14 _x17 _x10 _x1 _x20 _x7 _x8 _x6
  have h5 : ¬ p true 0 2 := fun t => c413 h t h1 h0 h3 h2 _x36
  exact c2 h h4 h5
theorem c12206 (_x13 : p false 2 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c732 h _x6 _x5 _x14 _x13 _x16 t
  exact c10592 h _x21 _x20 _x17 h0 _x11 _x19 _x16 _x15 _x1 _x12 _x13 _x6
theorem c12207 (_x24 : ¬ p true 0 3) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x37 : ¬ p true 3 4) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1708 h _x24 _x29 t _x37 _x26 _x35 _x40 _x42)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1698 h _x24 _x29 _x37 t _x26 _x35 _x40 _x42)
  exact c145 h _x25 _x22 _x28 h0 h1 _x41
theorem c12208 (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 0 5 := fun t => c489 h t h1 h4 _x36 h2 h3
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c376 h _x6 h6 _x14 _x12 h0 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 2 5 := fun t => c409 h h1 h9 h3 t _x36 h4
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : ¬ p false 2 6 := fun t => c12202 h h11 h7 h6 t _x4 _x12 _x17 _x10 _x1 _x20 _x7 _x6
  have h13 : ¬ p true 5 6 := fun t => c12204 h t h12 h11 _x36 h1 _x14 _x12 _x10 _x1 _x20 _x7 h0 _x6
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c12205 h t h14 h11 _x36 _x4 _x14 _x17 _x10 _x1 _x20 _x7 h0 _x6)
  have h16 : ¬ p false 0 2 := fun t => c622 h _x6 t _x12 h11 h15 h14
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c413 h h17 h9 h3 t h4 _x36
  have h19 : ¬ p false 2 4 := fun t => c12206 h t h15 h14 h12 h11 h7 h6 _x14 _x12 _x17 _x1 _x20 _x6
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c12207 h t h18 h13 _x37 h5 h10 h1 h9 h4 h2 _x29)
  have h22 : ¬ p true 2 3 := fun t => c237 h h1 h21 t h2 h8 h4
  have h23 : ¬ p true 3 6 := fun t => c247 h h1 h21 t h8 h2 h20
  exact c1688 h _x29 h22 _x37 h23 h5 h10 h18 h13
theorem c12209 (_x42 : p true 5 6) (_x18 : p false 3 6) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x12 : p false 2 3) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 _x28 _x36 _x42 t
  have h1 : ¬ p true 2 4 := fun t => c415 h _x25 _x22 _x31 _x42 _x36 t
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c738 h _x6 _x5 h2 h3 _x12 _x18
theorem c12210 (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1273 h _x1 _x7 _x10 _x11 _x4 t _x19 _x20)
  exact c12196 h _x2 _x21 _x19 h0 _x4 _x14 _x17 _x10 _x1 _x20 _x7 _x8 _x6
theorem c12211 (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c12174 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h9 : ¬ p false 0 4 := fun t => c12187 h t _x10 _x1 _x20 _x7 _x29 _x27
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c12203 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h12 : ¬ p true 2 5 := fun t => c409 h h10 h0 h5 t h11 h1
  have h13 : ¬ p true 0 5 := fun t => c489 h t h10 h1 h11 h2 h5
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c376 h h4 h14 h8 h7 h3 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c12208 h t h11 h9 h8 h7 h6 _x10 _x1 _x20 _x7 _x29 h4)
  have h18 : ¬ p true 2 3 := fun t => c179 h h10 h0 h16 h11 t h17
  have h19 : ¬ p true 0 3 := fun t => c153 h t h0 h2 h11 h1 h17
  have h20 : ¬ p true 3 6 := fun t => c151 h h10 h0 h2 h11 t h17
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h22 : ¬ p true 5 6 := fun t => c12209 h t h21 h14 h11 h10 h7 h5 h0 h2 h4
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c1703 h h19 _x29 h18 h20 h13 h12 t h22)
  have h25 : ¬ p true 0 2 := fun t => c413 h t h0 h5 h24 h1 h11
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h25)
  have h27 : p false 4 5 := Classical.byContradiction (fun t => c12210 h t h26 h23 h15 h9 h8 h6 _x10 _x1 _x20 _x7 h3 h4)
  have h28 : ¬ p false 2 4 := fun t => c738 h h4 h14 h27 t h7 h21
  have h29 : ¬ p false 3 4 := fun t => c622 h h4 h26 h7 t h27 h23
  exact c1275 h _x1 _x7 _x10 h15 h9 h28 h29 _x20
theorem c12212 (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 0 3 := fun t => c350 h _x6 t h4 _x10 _x14 h3
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : ¬ p true 2 4 := fun t => c385 h h1 h6 _x28 t h7 _x42
  have h9 : ¬ p true 4 5 := fun t => c12195 h _x42 t _x37 h1 _x36 h2 _x14 _x17 _x31 h6 h7 _x28 _x29 _x6
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : ¬ p false 1 6 := fun t => c856 h t _x10 _x17 h0 h10 h3
  exact c12190 h _x42 h12 h5 h11 h0 _x5 _x4 _x12 _x17 _x31 _x1 _x20 _x28 _x6
theorem c12213 (_x37 : ¬ p true 3 4) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 3 := fun t => c350 h _x6 t h2 _x10 _x14 h1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : ¬ p true 5 6 := fun t => c12212 h t _x37 _x12 _x5 _x4 _x17 _x14 _x31 _x36 _x10 _x1 _x20 _x28 _x29 _x6
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c322 h _x6 t _x12 h2 _x10 h7
  have h9 : ¬ p false 2 4 := fun t => c804 h _x10 h2 h5 t h1 h7
  have h10 : ¬ p false 1 4 := fun t => c836 h _x10 t h5 _x12 h1 h7
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c1034 h _x1 h8 h3 _x5 h10 h9 t _x20)
  have h14 : ¬ p true 1 6 := fun t => c449 h h0 h11 h12 h4 t _x31
  have h15 : ¬ p false 1 6 := fun t => c860 h t _x10 h13 h5 _x12 h1
  exact c11 h h15 h14
theorem c12214 (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 3 := fun t => c350 h _x6 t h2 _x10 _x14 h1
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c12213 h t _x12 _x5 _x4 _x17 _x14 _x31 _x36 _x10 _x1 _x20 _x28 _x29 _x6)
  have h8 : ¬ p true 1 6 := fun t => c569 h h0 h4 h7 h6 t _x31
  have h9 : ¬ p true 5 6 := fun t => c537 h h4 h5 _x31 t h6 h7
  have h10 : ¬ p true 2 4 := fun t => c125 h h0 h4 h7 t _x28 _x31
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h14 : ¬ p false 0 2 := fun t => c334 h _x6 t _x14 _x17 h2 h11
  have h15 : ¬ p false 3 4 := fun t => c804 h _x10 h2 t h13 h1 h12
  have h16 : ¬ p false 4 5 := fun t => c790 h h11 h2 _x12 h13 t h12
  have h17 : ¬ p false 1 4 := fun t => c816 h t h2 _x17 h12 h1 h13
  exact c1033 h _x1 h14 h3 _x5 h17 h15 h16 _x20
theorem c12215 (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 3 := fun t => c350 h h2 t h3 _x10 _x14 h1
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p false 2 3 := fun t => c12214 h t _x5 _x4 _x17 _x14 _x31 _x36 _x10 _x1 _x20 _x28 _x29 h2
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c237 h h0 h5 h10 _x28 t h7
  have h12 : ¬ p false 1 6 := fun t => c12106 h t _x14 h0 h8 h10 _x17 _x31 h6 h7 _x28 _x29 _x27
  exact c11 h h12 h11
theorem c12216 (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 3 := fun t => c350 h h1 t h2 _x10 _x14 h0
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c12215 h t _x4 _x17 _x14 _x31 _x36 _x10 _x1 _x20 _x28 _x29 _x27)
  have h9 : ¬ p false 2 3 := fun t => c372 h h1 h8 _x10 h2 t h0
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c237 h h7 h4 h10 _x28 t h6
  have h12 : ¬ p true 4 5 := fun t => c117 h h7 h4 h10 _x28 _x31 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  exact c12135 h h13 h14 _x36 _x14 h7 h8 h10 _x17 _x31 h5 h6 _x28 _x29 _x27
theorem c12217 (_x5 : ¬ p false 0 5) (_x30 : p true 1 4) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 3 4 := fun t => c718 h h0 _x4 t _x17 _x14 _x15
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 2 3 := fun t => c12103 h _x4 _x5 t _x17 _x31 _x1 _x41 _x7 _x29 _x27
  have h7 : ¬ p true 2 4 := fun t => c125 h h5 _x24 h2 t h4 _x31
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  exact c10827 h _x4 _x24 _x15 _x30 h3 h8 _x17 _x14 h9 h0
theorem c12218 (_x17 : p false 3 5) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 3 := fun t => c350 h h1 t h3 h2 _x14 h0
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c12216 h t _x17 _x14 _x31 _x36 h2 _x1 _x20 h8 _x29 _x27)
  have h10 : ¬ p false 1 4 := fun t => c470 h h1 h9 t h2 _x14 h0
  have h11 : ¬ p false 3 4 := fun t => c718 h h1 h9 t _x17 _x14 h0
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c12217 h t h12 h9 _x17 h5 _x14 _x31 h0 _x1 h7 _x7 _x29 _x27)
  have h15 : ¬ p false 2 3 := fun t => c372 h h1 h14 h2 h3 t h0
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p false 2 4 := fun t => c10895 h h9 h10 h4 _x7 h11 _x17 _x1 h15 h0 t h14
  have h18 : ¬ p false 1 6 := fun t => c12121 h t h13 _x14 h9 h16 _x17 _x31 h6 h3 h1
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  exact c187 h h5 h6 h20 h7 h19 h16
theorem c12219 (_x25 : p true 0 4) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c127 h _x25 _x24 _x38 _x31 _x28 t
  have h1 : ¬ p true 3 6 := fun t => c529 h _x25 _x22 _x31 _x38 t _x41
  have h2 : ¬ p true 1 6 := fun t => c573 h _x25 _x24 _x38 _x31 t _x41
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h6 : ¬ p false 3 4 := fun t => c852 h h5 _x10 _x14 h3 t h4
  have h7 : ¬ p false 0 2 := fun t => c330 h _x6 t _x14 _x10 _x8 h4
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  exact c79 h _x25 h9 _x28 _x31 _x38 h8
theorem c12220 (_x5 : ¬ p false 0 5) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 0 4 := fun t => c12219 h t h3 h2 _x14 _x31 _x10 h1 _x41 h0 _x8 _x6
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 5 6 := fun t => c525 h h2 h1 h6 _x41 t h3
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c594 h _x6 h5 t _x8 _x10 h8
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h12 : ¬ p false 2 3 := fun t => c12060 h _x5 _x14 t h5 _x17 _x1 _x41 _x7 _x8 _x6
  have h13 : ¬ p true 2 4 := fun t => c125 h h11 h2 h10 t h0 _x31
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1231 h _x1 _x7 _x9 t _x3 h12 h9 _x17)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  exact c478 h _x6 h5 h15 _x14 _x10 h14
theorem c12221 (_x14 : p false 2 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 0 3 := fun t => c350 h h6 t h5 h1 _x14 h0
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 3 5 := fun t => c12218 h t _x14 _x31 _x36 _x1 _x20 _x7 _x29 _x27
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c12219 h t h10 h8 _x14 _x31 h1 h2 h3 h4 h5 h6
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c470 h h6 h12 t h1 _x14 h0
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c525 h h8 h2 h14 h3 t h10
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c594 h h6 h12 t h5 h1 h16
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c12220 h t h13 h9 h7 _x14 _x31 h1 _x1 h3 _x7 h5 h6)
  have h19 : ¬ p false 2 3 := fun t => c372 h h6 h18 h1 h5 t h0
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c1231 h _x1 _x7 h13 t h7 h19 h17 h9)
  have h21 : ¬ p false 2 4 := fun t => c480 h h18 h12 t h0 h20 h1
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : ¬ p true 3 6 := fun t => c149 h h8 h2 h4 h22 h3 t
  have h24 : ¬ p true 0 2 := fun t => c93 h h8 t h22 h14 _x31 h10
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h24)
  exact c330 h h6 h26 _x14 h1 h5 h25
theorem c12222 (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x12 : p false 2 3) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 4 5 := fun t => c860 h h0 _x10 t h2 _x12 h1
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12171 h _x32 h4 t _x42 _x36 _x25 _x35 _x12 _x17 _x22 _x28 _x29 _x27)
  have h6 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 _x28 h5 t h4
  have h7 : ¬ p true 0 3 := fun t => c117 h _x25 t h5 _x28 _x31 h4
  exact c1750 h h7 _x29 _x37 h6 _x27 _x32 _x36 _x42
theorem c12223 (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 5 6 := fun t => c389 h _x25 h1 h2 h0 t _x41
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12105 h _x14 _x5 t _x17 _x31 _x1 _x41 _x7 _x29 _x27)
  have h10 : ¬ p true 1 6 := fun t => c487 h h8 _x25 _x41 t h2 h0
  have h11 : ¬ p false 0 2 := fun t => c322 h h7 t h9 h6 _x10 h4
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c12222 h t h10 h9 h3 _x25 _x17 h0 _x31 _x36 _x10 h1 h2 _x29 _x27)
  have h15 : ¬ p true 3 5 := fun t => c31 h _x25 h1 h2 h0 t h14
  have h16 : ¬ p true 2 3 := fun t => c59 h _x25 h1 _x31 h0 t h14
  have h17 : ¬ p true 4 5 := fun t => c12199 h h13 t h3 h14 h8 h16 _x36 _x25 _x31 _x41 h2 _x29 _x27
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c1755 h t _x29 h16 h15 _x27 h10 _x36 h3)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h20 : ¬ p true 1 4 := fun t => c101 h h18 h13 h0 _x31 t h14
  have h21 : ¬ p false 1 4 := fun t => c844 h h12 t h19 _x17 h9 h5
  exact c9 h h21 h20
theorem c12224 (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c12221 h t _x31 _x36 _x1 _x20 _x7 _x29 _x27
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c12223 h t h9 _x17 h0 _x31 _x36 h3 _x1 h5 _x7 _x29 _x27)
  have h11 : ¬ p false 2 3 := fun t => c372 h h8 h10 h3 h7 t h2
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c145 h h9 h4 h6 h12 t h5
  have h14 : ¬ p true 3 4 := fun t => c59 h h9 h4 _x31 h1 h12 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : ¬ p false 0 2 := fun t => c342 h h10 t h2 h15 h7 h3
  have h18 : ¬ p false 1 4 := fun t => c612 h h8 h10 h3 t h16 h15
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c1484 h h17 _x7 h11 h0 _x4 h18 t _x20)
  have h21 : ¬ p true 1 6 := fun t => c453 h h9 h19 h1 _x31 t h5
  have h22 : ¬ p false 1 6 := fun t => c620 h h8 h10 h20 h16 h7 t
  exact c11 h h22 h21
theorem c12225 (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12105 h _x14 _x5 t _x17 _x31 _x1 _x41 _x7 _x29 _x27)
  exact c12145 h _x5 _x4 _x14 h0 _x17 _x31 _x1 _x41 _x7 _x29 _x27
theorem c12226 (_x17 : p false 3 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c12221 h t _x31 _x36 _x1 _x20 _x7 _x29 _x27
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c12224 h t _x17 _x31 _x36 _x1 _x20 _x7 _x29 _x27)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c12225 h t h9 _x17 h0 _x31 _x1 h5 _x7 _x29 _x27)
  have h11 : ¬ p false 2 3 := fun t => c372 h h8 h10 h3 h7 t h2
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p false 1 6 := fun t => c12108 h t _x36 h1 h9 h10 h12 _x17 _x31 h4 h5 h6 h7 _x27
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c851 h h14 _x31 h1 h12 t h5
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c594 h h8 h9 h16 h7 h3 t
  have h18 : ¬ p false 2 4 := fun t => c736 h h8 h10 _x17 h16 t h2
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c1562 h _x7 h11 h18 h0 h13 t _x20 h17)
  have h22 : ¬ p true 0 2 := fun t => c417 h t h4 _x31 h19 h5 h20
  have h23 : ¬ p false 0 2 := fun t => c342 h h10 t h2 h21 h7 h3
  exact c2 h h23 h22
theorem c12227 (_x25 : p true 0 4) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 5 6 := fun t => c389 h _x25 _x22 _x28 _x35 t _x41
  have h4 : ¬ p true 3 4 := fun t => c31 h _x25 _x22 _x28 _x35 _x38 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h7 : ¬ p false 2 4 := fun t => c804 h _x10 h1 h6 t h0 h5
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c63 h _x25 _x22 _x31 _x38 t h8
  have h10 : ¬ p true 0 3 := fun t => c127 h _x25 t _x38 _x31 _x28 h8
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c1760 h h10 _x29 h9 h4 _x27 t _x36 h3)
  have h13 : ¬ p false 0 5 := fun t => c372 h h2 t _x10 h1 h11 h0
  have h14 : ¬ p true 0 5 := fun t => c487 h t _x25 _x41 h12 _x28 _x35
  exact c5 h h13 h14
theorem c12228 (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 3 4 := fun t => c12047 h _x15 t _x5 _x14 _x12 _x4 _x17 _x31 _x1 _x41 _x7 _x29 _x27
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c543 h h0 h2 t _x41 h7 h1
  have h9 : ¬ p true 2 4 := fun t => c27 h h0 h2 h3 t h7 h1
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  exact c256 h h5 _x4 h11 _x12 h4 h10
theorem c12229 (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 5 6 := fun t => c594 h h1 h0 h2 _x8 _x10 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 1 4 := fun t => c749 h t _x28 _x33 _x38 h4 _x41
  have h6 : ¬ p true 2 4 := fun t => c385 h _x26 _x22 _x28 t _x41 h4
  have h7 : ¬ p true 3 6 := fun t => c265 h _x26 _x22 _x28 _x33 t h4
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c1851 h _x25 h5 _x37 t _x27 _x32 _x36 h7)
  exact c12067 h h8 h6 h5 _x36 _x32 _x26 _x33 _x38 _x31 _x22 _x41 _x28 _x27
theorem c12230 (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 0 4 := fun t => c12227 h t h3 h2 _x31 _x36 _x10 h1 _x41 h0 _x29 _x27
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p false 2 3 := fun t => c12228 h t _x5 h5 _x17 _x14 _x31 h6 _x1 _x41 _x7 _x29 _x27
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c12076 h t h8 h2 h10 h3 _x31 h1 _x41 h0 h7 _x27
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c12229 h t h11 h10 h8 h4 h3 _x31 _x36 _x10 h1 _x41 h0 h7 _x27)
  have h13 : ¬ p true 1 4 := fun t => c51 h h8 h1 t h12 h10 h2
  have h14 : ¬ p true 4 5 := fun t => c23 h h8 h1 h0 h10 h12 t
  have h15 : ¬ p true 2 4 := fun t => c27 h h8 h1 h0 t h12 h3
  have h16 : ¬ p true 5 6 := fun t => c745 h _x31 h0 h10 h12 _x41 t
  exact c1855 h h4 h13 h15 h14 _x27 h11 _x36 h16
theorem c12231 (_x16 : p false 3 4) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c372 h _x6 _x5 _x10 _x8 t _x15
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 5 6 := fun t => c594 h _x6 _x4 _x16 _x8 _x10 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c749 h t _x28 h1 _x38 h3 _x41
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c612 h _x6 _x5 _x10 h5 _x16 t
  have h7 : ¬ p false 2 4 := fun t => c492 h _x6 _x5 _x10 h5 t _x15
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  exact c763 h _x31 _x28 h9 _x41 h8 _x38
theorem c12232 (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 2 5 := fun t => c12221 h t _x31 _x36 _x1 _x20 _x7 _x29 _x27
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p false 3 5 := fun t => c12226 h t _x31 _x36 _x1 _x20 _x7 _x29 _x27
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c12227 h t h10 h8 _x31 _x36 h1 h2 h3 h4 _x29 _x27
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c12230 h t h9 h7 _x31 _x36 h1 _x1 h3 _x7 _x29 _x27)
  have h14 : ¬ p false 2 3 := fun t => c372 h h6 h13 h1 h5 t h0
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p false 3 4 := fun t => c12231 h t h13 h12 h10 _x31 h0 h1 h3 h4 h5 h6
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c851 h t _x31 h8 h15 h17 h3
  have h19 : ¬ p true 5 6 := fun t => c745 h _x31 h4 h15 h17 h3 t
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c12080 h t h19 h11 h18 _x36 h13 h15 h12 h10 _x31 h3 h4 h5 _x27)
  have h22 : ¬ p false 2 4 := fun t => c480 h h13 h12 t h0 h20 h1
  have h23 : ¬ p true 3 6 := fun t => c769 h h21 h4 h8 h10 t h3
  have h24 : ¬ p true 0 5 := fun t => c51 h t h2 h21 h17 h15 h8
  have h25 : ¬ p true 0 2 := fun t => c53 h t h2 h21 h17 h10 h8
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c1140 h h25 t h11 h24 h18 _x36 h23 h19)
  exact c61 h h27 h2 _x31 h8 h26 h17
theorem c12233 (_x42 : p true 5 6) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 0 3 := fun t => c350 h _x6 t _x8 _x10 _x14 _x15
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 2 4 := fun t => c385 h h0 h2 _x28 t h3 _x42
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c856 h t _x10 _x17 _x16 h5 _x15
  have h7 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 _x16 h5 _x15 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c1118 h _x1 h1 _x4 _x5 h6 t _x20 h7)
  have h9 : ¬ p false 0 2 := fun t => c330 h _x6 t _x14 _x10 _x8 h8
  have h10 : ¬ p false 1 4 := fun t => c840 h _x10 t _x16 h8 _x15 _x14
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  exact c433 h h0 h11 _x28 h12 h3 _x42
theorem c12234 (_x37 : ¬ p true 3 4) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 3 := fun t => c350 h _x6 t h2 _x10 _x14 _x15
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p true 5 6 := fun t => c12233 h t h7 _x5 _x4 _x17 _x14 _x15 _x10 _x1 _x20 _x28 h2 _x6
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c322 h _x6 t _x12 h2 _x10 h9
  have h11 : ¬ p false 2 4 := fun t => c804 h _x10 h2 h7 t _x15 h9
  have h12 : ¬ p false 1 4 := fun t => c836 h _x10 t h7 _x12 _x15 h9
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c1034 h _x1 h10 h3 _x5 h12 h11 t _x20)
  have h16 : ¬ p true 3 6 := fun t => c149 h h4 h5 _x28 h14 h6 t
  have h17 : ¬ p false 1 6 := fun t => c860 h t _x10 h15 h7 _x12 _x15
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c237 h h1 h4 t _x28 h18 h6
  have h20 : ¬ p true 2 5 := fun t => c487 h h0 h1 h6 h18 _x28 t
  have h21 : ¬ p true 4 5 := fun t => c439 h h0 h13 _x28 h18 h6 t
  exact c1687 h _x29 h19 _x37 h16 _x31 h20 h21 h8
theorem c12235 (_x16 : p false 3 4) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c350 h _x6 t _x8 _x10 _x14 _x15
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 5 6 := fun t => c12233 h t _x16 _x5 _x4 _x17 _x14 _x15 _x10 _x1 _x20 _x28 _x8 _x6
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c322 h _x6 t _x12 _x8 _x10 h4
  have h6 : ¬ p false 2 4 := fun t => c804 h _x10 _x8 _x16 t _x15 h4
  have h7 : ¬ p false 1 4 := fun t => c836 h _x10 t _x16 _x12 _x15 h4
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c1034 h _x1 h5 h0 _x5 h7 h6 t _x20)
  have h10 : ¬ p true 1 6 := fun t => c201 h h1 h8 _x28 t h2 _x37
  have h11 : ¬ p false 1 6 := fun t => c860 h t _x10 h9 _x16 _x12 _x15
  exact c11 h h11 h10
theorem c12236 (_x11 : ¬ p false 1 6) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x24 : p true 0 3) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 2 4 := fun t => c385 h h0 h1 _x28 t h2 _x42
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 0 2 := fun t => c201 h _x24 t _x28 h5 h2 _x37
  have h7 : ¬ p true 1 4 := fun t => c565 h h0 _x24 _x37 t h5 _x42
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h10 : ¬ p false 5 6 := fun t => c322 h _x6 h8 _x12 _x8 _x10 t
  exact c12192 h h9 h10 _x11 h8 h4 _x5 _x15 _x4 _x1 _x20 _x8 _x6
theorem c12237 (_x42 : p true 5 6) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c12234 h t _x12 _x5 _x4 _x17 _x14 _x31 h0 _x10 _x1 _x20 _x28 _x29 _x6)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 0 3 := fun t => c350 h _x6 t h4 _x10 _x14 h0
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p true 2 5 := fun t => c389 h h3 h7 _x28 t _x42 h8
  have h10 : ¬ p true 2 4 := fun t => c385 h h2 h7 _x28 t h8 _x42
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c12236 h t _x42 h1 _x12 _x5 _x4 h6 h0 _x10 _x1 _x20 _x28 h4 _x6)
  have h12 : ¬ p false 0 2 := fun t => c334 h _x6 t _x14 _x17 h4 h11
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c433 h h2 h13 _x28 t h8 _x42
  have h15 : ¬ p true 2 3 := fun t => c625 h h2 h13 t h1 h8 _x42
  have h16 : ¬ p true 1 6 := fun t => c201 h h6 h13 _x28 t h8 h1
  exact c1187 h _x29 h14 _x31 h16 h15 h10 h9 _x36
theorem c12238 (_x13 : p false 2 4) (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c816 h t _x8 _x17 _x21 _x15 _x13
  have h1 : ¬ p false 4 5 := fun t => c790 h _x11 _x8 _x12 _x13 t _x21
  exact c1033 h _x1 _x2 _x3 _x5 h0 _x16 h1 _x20
theorem c12239 (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x8 : p false 1 3) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c12238 h t _x11 _x2 _x21 _x16 _x12 _x5 _x17 _x3 _x15 _x1 _x20 _x8
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1035 h _x1 _x2 _x3 _x5 t h0 _x16 _x20)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c1032 h _x1 _x2 _x3 _x5 h0 _x16 t _x20)
  exact c800 h h1 _x8 _x12 _x15 _x21 h2
theorem c12240 (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 0 3 := fun t => c350 h _x6 t h1 _x10 _x14 h0
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c12234 h t _x12 _x5 _x4 _x17 _x14 _x31 h0 _x10 _x1 _x20 _x28 _x29 _x6)
  have h6 : ¬ p false 3 4 := fun t => c12235 h t h5 _x12 _x5 _x4 _x17 _x14 h0 _x10 _x1 _x20 _x28 h1 _x6
  have h7 : ¬ p true 5 6 := fun t => c12237 h t _x12 _x5 _x4 _x17 _x14 _x31 _x36 _x10 _x1 _x20 _x28 _x29 _x6
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c322 h _x6 t _x12 h1 _x10 h8
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c201 h h3 h10 _x28 t h4 h5
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  exact c12239 h h12 h9 h1 h8 h6 _x12 _x5 _x17 h2 h0 _x1 _x20
theorem c12241 (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c852 h _x11 _x10 _x14 t _x16 _x18
  have h1 : ¬ p false 1 4 := fun t => c840 h _x10 t _x16 _x18 _x15 _x14
  have h2 : ¬ p false 4 5 := fun t => c806 h _x11 _x8 _x16 t _x14 _x15
  exact c1034 h _x1 _x2 _x3 _x5 h1 h0 h2 _x20
theorem c12242 (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 3 := fun t => c350 h _x6 t h2 _x10 _x14 h1
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p false 2 3 := fun t => c12240 h t _x5 _x4 _x17 _x14 _x31 _x36 _x10 _x1 _x20 _x28 _x29 _x6
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c145 h h0 h5 _x28 h9 t h6
  have h11 : ¬ p true 1 6 := fun t => c237 h h0 h4 h9 _x28 t h6
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : ¬ p false 0 2 := fun t => c330 h _x6 t _x14 _x10 h2 h12
  have h15 : ¬ p false 3 4 := fun t => c12241 h t h14 h13 h12 _x5 h3 _x14 h1 _x10 _x1 _x20 h2
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c23 h h7 h5 _x28 h9 h16 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c814 h h13 h2 _x17 h18 t h1
  have h20 : ¬ p false 1 4 := fun t => c820 h t h2 h12 h1 _x14 h18
  exact c1035 h _x1 h14 h3 _x5 h20 h19 h15 _x20
theorem c12243 (_x16 : p false 3 4) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 2 3 := fun t => c372 h h2 _x5 _x10 _x8 t h3
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c350 h h2 t _x8 _x10 _x14 h3
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c840 h _x10 t _x16 h1 h3 _x14
  have h9 : ¬ p false 4 5 := fun t => c620 h h2 _x5 t _x16 _x8 h0
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 _x28 h5 t h11
  have h13 : ¬ p true 2 5 := fun t => c55 h h7 _x22 h10 h11 t h5
  have h14 : ¬ p true 0 5 := fun t => c115 h t h7 h5 _x28 h10 h11
  exact c1911 h h14 _x31 h13 h12 _x27 _x32 _x36 _x39
theorem c12245 (_x26 : p true 0 5) (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 4 5 := fun t => c23 h _x26 _x22 _x28 _x33 _x37 t
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c814 h h0 _x8 _x17 h4 t h2
  have h6 : ¬ p false 1 4 := fun t => c820 h t _x8 h1 h2 _x14 h4
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h9 : ¬ p true 3 5 := fun t => c27 h _x26 _x22 _x28 h7 _x37 t
  have h10 : ¬ p true 2 5 := fun t => c123 h _x26 _x24 _x37 h8 _x28 t
  exact c1891 h _x31 h10 h9 h3 _x27 _x32 _x36 _x39
theorem c12246 (_x13 : p false 2 4) (_x26 : ¬ p true 0 5) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 1 4 := fun t => c496 h h2 _x5 _x14 _x13 t h0
  have h4 : ¬ p false 4 5 := fun t => c814 h h0 _x8 _x17 t _x13 h1
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c6930 h _x28 _x31 _x27 _x26 _x36 _x23 h5 _x41 _x24 h6 t _x32)
  exact c33 h _x24 _x22 _x28 h7 h6 _x37
theorem c12247 (_x30 : p true 1 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c237 h _x25 _x24 _x33 _x28 t _x41
  have h1 : ¬ p true 3 6 := fun t => c145 h _x25 _x22 _x28 _x33 t _x41
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11585 h _x33 _x25 _x36 _x37 h1 _x41 _x30 _x22 _x24 t _x34 _x27 _x26)
  have h3 : ¬ p true 2 5 := fun t => c33 h _x24 _x22 _x28 t h2 _x37
  exact c6930 h _x28 _x31 _x27 _x26 _x36 _x23 _x30 _x41 _x24 h2 h3 h0
theorem c12248 (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 3 := fun t => c350 h h1 t h2 _x10 _x14 h0
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c12242 h t _x4 _x17 _x14 _x31 _x36 _x10 _x1 _x20 _x28 _x29 h1)
  have h9 : ¬ p false 2 3 := fun t => c372 h h1 h8 _x10 h2 t h0
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c145 h h7 h5 _x28 h10 t h6
  have h12 : ¬ p true 1 6 := fun t => c237 h h7 h4 h10 _x28 t h6
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : ¬ p false 0 2 := fun t => c330 h h1 t _x14 _x10 h2 h13
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p false 3 4 := fun t => c12243 h t h12 h11 h8 h7 _x14 _x31 _x36 _x10 h5 _x28 h2 _x27
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c12245 h t h17 h12 h11 h10 _x17 h4 _x14 _x31 _x36 h5 _x28 h2 _x27
  have h19 : ¬ p false 2 4 := fun t => c12246 h t h18 h17 h15 h12 h8 _x17 h4 _x14 _x31 _x36 h5 h6 _x28 h2 _x27
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c12247 h t h20 h18 h17 h15 h10 h7 h4 _x31 _x36 h5 h6 _x28 _x27
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h23 : ¬ p false 4 5 := fun t => c820 h h22 h2 h13 h0 _x14 t
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h25 : ¬ p true 2 5 := fun t => c33 h h4 h5 _x28 t h24 h17
  have h26 : ¬ p true 3 5 := fun t => c25 h h7 h5 _x28 h10 t h24
  exact c1911 h h18 _x31 h25 h26 _x27 h12 _x36 h11
theorem c12249 (_x12 : p false 2 3) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c470 h _x6 _x4 t _x10 _x14 _x15
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p false 3 4 := fun t => c718 h _x6 _x4 t _x17 _x14 _x15
  have h3 : ¬ p false 0 3 := fun t => c350 h _x6 t _x8 _x10 _x14 _x15
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 4 5 := fun t => c724 h _x6 _x4 t _x17 _x12 _x15
  have h7 : ¬ p false 2 4 := fun t => c10827 h _x4 h4 _x15 h1 h5 _x12 _x17 _x14 t _x6
  have h8 : ¬ p false 0 2 := fun t => c322 h _x6 t _x12 _x8 _x10 _x21
  exact c1032 h _x1 h8 h3 _x5 h7 h2 h6 _x20
theorem c12250 (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c718 h _x6 _x4 t _x17 _x14 _x15
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : ¬ p false 1 4 := fun t => c470 h _x6 _x4 t _x10 _x14 _x15
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c350 h _x6 t _x8 _x10 _x14 _x15
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 5 6 := fun t => c12177 h t h8 h1 h3 _x4 _x14 _x17 h5 h6 h7 _x6
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c12249 h t h10 _x5 _x4 _x17 _x14 _x15 _x10 _x1 _x20 _x8 _x6
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c23 h h8 h5 h7 h12 h1 t
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c602 h _x6 _x4 h14 _x10 _x8 t
  have h16 : ¬ p false 1 6 := fun t => c604 h _x6 _x4 h14 _x17 _x8 t
  exact c1230 h _x1 _x7 h2 h16 h4 h11 h0 h15
theorem c12251 (_x17 : p false 3 5) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 3 := fun t => c350 h h1 t h3 h2 _x14 h0
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c12232 h t _x36 _x1 _x20 _x7 _x29 _x27
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c12248 h t _x17 _x14 h6 _x36 h2 _x1 _x20 h9 _x29 _x27)
  have h11 : ¬ p false 1 4 := fun t => c470 h h1 h10 t h2 _x14 h0
  have h12 : ¬ p false 3 4 := fun t => c718 h h1 h10 t _x17 _x14 h0
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c12250 h t h10 _x17 _x14 h0 h2 _x1 _x20 _x7 h3 h1)
  have h16 : ¬ p false 2 3 := fun t => c372 h h1 h15 h2 h3 t h0
  have h17 : ¬ p false 2 4 := fun t => c10895 h h10 h11 h4 _x7 h12 _x17 _x1 h16 h0 t h15
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : ¬ p true 3 6 := fun t => c149 h h5 h7 h9 h19 h8 t
  have h21 : ¬ p true 1 6 := fun t => c187 h h5 h7 t h8 h19 h18
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : ¬ p true 0 5 := fun t => c12245 h t h14 h21 h20 h18 _x17 h5 _x14 h6 _x36 h7 h9 h3 _x27
  have h24 : ¬ p false 0 2 := fun t => c330 h h1 t _x14 h2 h3 h22
  have h25 : ¬ p false 4 5 := fun t => c602 h h1 h10 t h2 h3 h22
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c2 h h24 t)
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c19 h h25 t)
  have h28 : ¬ p true 2 5 := fun t => c33 h h5 h7 h9 t h27 h14
  exact c6930 h h9 h6 _x27 h23 _x36 h26 h13 h8 h5 h27 h28 h21
theorem c12252 (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 _x16 _x13 _x15 t
  have h1 : ¬ p false 3 6 := fun t => c818 h _x10 _x8 t _x15 _x13 _x19
  exact c1118 h _x1 _x3 _x4 _x5 _x11 h1 _x20 h0
theorem c12253 (_x32 : p true 1 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x38 : p true 3 5) (_x3 : ¬ p false 0 3) (_x31 : ¬ p true 1 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 3 := fun t => c237 h h0 h3 t _x28 _x32 h5
  have h8 : ¬ p true 2 5 := fun t => c487 h h2 h0 h5 _x32 _x28 t
  have h9 : ¬ p true 4 5 := fun t => c545 h h3 h4 _x32 h5 t _x38
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c860 h t _x10 h10 h1 _x12 _x15
  have h12 : ¬ p false 2 4 := fun t => c12252 h t h11 h10 _x4 h1 _x5 _x3 _x15 _x10 _x1 _x20 h6
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c149 h h3 h4 _x28 h13 h5 t
  have h15 : ¬ p true 5 6 := fun t => c385 h h2 h4 _x28 h13 h5 t
  exact c1687 h _x29 h7 _x37 h14 _x31 h8 h9 h15
theorem c12254 (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 4 5 := fun t => c806 h h2 h1 _x16 t _x14 h0
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p true 2 3 := fun t => c25 h _x25 _x22 _x28 t _x38 h4
  have h6 : ¬ p true 2 4 := fun t => c29 h _x24 _x22 _x28 t h4 _x38
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c804 h _x10 h1 _x16 h7 h0 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c389 h _x25 _x22 _x28 t h9 _x41
  have h11 : ¬ p true 1 4 := fun t => c525 h _x24 _x22 t _x41 h9 _x38
  exact c1187 h _x29 h11 _x31 _x32 h5 h6 h10 _x36
theorem c12255 (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x38 : p true 3 5) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c12254 h t h5 h0 _x38 h1 _x14 _x31 _x36 _x10 h3 h4 _x28 _x29)
  have h7 : ¬ p true 2 3 := fun t => c237 h h5 h1 t _x28 h6 h4
  have h8 : ¬ p false 2 3 := fun t => c12253 h h6 t _x4 _x37 _x5 _x38 _x3 _x31 h2 _x10 _x1 _x20 _x28 _x29
  exact c12 h h8 h7
theorem c12256 (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 0 3 := fun t => c350 h _x6 t h1 _x10 _x14 h0
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c12255 h t _x37 _x5 _x38 h2 _x14 _x31 _x36 _x10 _x1 _x20 _x28 _x29)
  have h8 : ¬ p false 1 4 := fun t => c470 h _x6 h7 t _x10 _x14 h0
  have h9 : ¬ p false 5 6 := fun t => c594 h _x6 h7 h6 h1 _x10 t
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  exact c525 h h3 h4 h10 h5 h11 _x38
theorem c12257 (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c27 h _x26 _x22 _x28 t _x37 _x38
  have h1 : ¬ p true 1 6 := fun t => c543 h _x26 _x22 t _x41 _x37 _x38
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c1187 h _x29 t _x31 h1 _x33 h0 _x35 _x36)
  have h3 : ¬ p true 5 6 := fun t => c525 h _x24 _x22 h2 _x41 t _x38
  have h4 : ¬ p true 3 6 := fun t => c523 h _x26 _x22 h2 _x41 t _x38
  have h5 : ¬ p true 0 2 := fun t => c75 h _x26 t _x28 h2 _x37 _x38
  exact c1595 h h5 _x33 h0 _x35 _x27 h1 h4 h3
theorem c12258 (_x5 : ¬ p false 0 5) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 3 := fun t => c350 h h1 t h2 _x10 _x14 h0
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c12256 h t _x5 _x38 _x14 _x31 _x36 _x10 _x1 _x20 _x28 _x29 h1)
  have h9 : ¬ p true 1 6 := fun t => c543 h h7 h5 t h6 h8 _x38
  have h10 : ¬ p true 2 4 := fun t => c27 h h7 h5 _x28 t h8 _x38
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : ¬ p false 0 4 := fun t => c478 h h1 t h12 _x14 _x10 h11
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c31 h h14 h5 _x28 t _x38 h8
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12257 h t h15 h8 h7 _x38 h4 _x31 _x36 h5 h6 _x28 _x29 _x27)
  have h17 : ¬ p true 1 4 := fun t => c131 h h7 h14 t _x28 h16 _x38
  have h18 : ¬ p true 4 5 := fun t => c23 h h7 h5 _x28 h16 h8 t
  have h19 : ¬ p true 3 6 := fun t => c145 h h14 h5 _x28 h16 t h6
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  exact c820 h h20 h2 h22 h0 _x14 h21
theorem c12259 (_x25 : p true 0 4) (_x16 : p false 3 4) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c12254 h t _x25 _x16 _x38 _x24 _x14 _x31 _x36 _x10 _x22 _x41 _x28 _x29)
  exact c237 h _x25 _x24 _x33 _x28 h0 _x41
theorem c12260 (_x16 : p false 3 4) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 0 3 := fun t => c350 h _x6 t h1 _x10 _x14 h0
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 0 4 := fun t => c12259 h t _x16 _x33 _x38 h3 _x14 _x31 _x36 _x10 _x22 _x41 _x28 _x29
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c470 h _x6 h5 t _x10 _x14 h0
  have h7 : ¬ p false 5 6 := fun t => c594 h _x6 h5 _x16 h1 _x10 t
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  exact c525 h h3 _x22 h8 _x41 h9 _x38
theorem c12261 (_x25 : p true 0 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 _x28 t _x38 _x37
  have h2 : ¬ p true 3 6 := fun t => c145 h _x25 _x22 _x28 _x33 t _x41
  have h3 : ¬ p true 1 6 := fun t => c237 h _x25 _x24 _x33 _x28 t _x41
  have h4 : ¬ p true 4 5 := fun t => c25 h _x25 _x22 _x28 _x33 _x38 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c1906 h t _x31 h1 h4 _x27 h3 _x36 h2)
  have h8 : ¬ p false 1 4 := fun t => c820 h t _x8 h5 h0 _x14 h6
  have h9 : ¬ p true 1 4 := fun t => c131 h h7 _x25 t _x28 _x33 _x38
  exact c9 h h8 h9
theorem c12262 (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c12232 h t _x36 _x1 _x20 _x7 _x29 _x27
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 0 3 := fun t => c350 h h7 t h6 h2 _x14 h1
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p false 3 5 := fun t => c12251 h t _x14 _x36 _x1 _x20 _x7 _x29 _x27
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c12258 h t h11 _x14 h0 _x36 h2 _x1 _x20 h5 _x29 _x27)
  have h13 : ¬ p false 2 3 := fun t => c372 h h7 h12 h2 h6 t h1
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p false 3 4 := fun t => c12260 h t h14 h11 _x14 h0 _x36 h2 h3 h4 h5 _x29 h7
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c12261 h t h16 h14 h11 h9 _x14 h0 _x36 h3 h4 h5 h6 _x27
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c470 h h7 h18 t h2 _x14 h1
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1231 h _x1 _x7 h19 t h8 h13 h15 h10)
  have h22 : ¬ p false 2 4 := fun t => c480 h h12 h18 t h1 h21 h2
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h24 : ¬ p true 3 6 := fun t => c149 h h9 h3 h5 h23 h4 t
  have h25 : ¬ p true 1 6 := fun t => c187 h h9 h3 t h4 h23 h14
  have h26 : ¬ p true 4 5 := fun t => c29 h h9 h3 h5 h23 t h11
  have h27 : ¬ p true 0 5 := fun t => c47 h t h3 h20 h23 h14 h11
  have h28 : ¬ p true 2 5 := fun t => c49 h h9 h3 h20 h23 t h11
  exact c1906 h h27 h0 h28 h26 _x27 h25 _x36 h24
theorem c12263 (_x24 : ¬ p true 0 3) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c1750 h _x24 _x29 _x37 t _x27 _x32 _x36 _x42)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c1760 h _x24 _x29 t _x37 _x27 _x32 _x36 _x42)
  have h6 : ¬ p false 1 4 := fun t => c562 h h2 h3 h1 t _x10 h0
  have h7 : ¬ p true 1 4 := fun t => c131 h _x26 _x25 t _x28 h5 h4
  exact c9 h h6 h7
theorem c12264 (_x33 : ¬ p true 2 3) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x16 : p false 3 4) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 2 4 := fun t => c804 h _x10 h0 _x16 t h1 h2
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p true 1 4 := fun t => c12168 h h4 _x32 _x27 _x26 t _x33 _x42 _x36 _x35 _x22 _x28 _x29
  have h7 : ¬ p false 1 4 := fun t => c836 h _x10 t _x16 h5 h1 h2
  exact c9 h h7 h6
theorem c12265 (_x12 : p false 2 3) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 4 5 := fun t => c860 h _x11 _x10 t _x16 _x12 _x15
  have h1 : ¬ p false 1 4 := fun t => c836 h _x10 t _x16 _x12 _x15 _x21
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  exact c115 h _x26 _x24 _x33 _x28 h3 h2
theorem c12266 (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p false 2 5 := fun t => c12262 h t _x36 _x1 _x20 _x7 _x29 _x27
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h12 : ¬ p true 5 6 := fun t => c389 h h11 h6 h8 h3 t h7
  have h13 : ¬ p true 1 6 := fun t => c487 h h1 h11 h7 t h8 h3
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p false 2 4 := fun t => c804 h h5 h9 h0 t h4 h14
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c12263 h t h13 h12 h11 _x37 h1 _x36 h5 h8 _x29 _x27)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12264 h t h13 h12 h0 h1 h3 _x36 h5 h6 h8 _x29 _x27)
  have h19 : ¬ p false 2 3 := fun t => c12265 h t h18 h17 h15 h14 h0 h1 h4 h5 h8
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c936 h _x1 t _x4 _x5 _x7 h19 h16 h2)
  have h21 : ¬ p false 1 4 := fun t => c562 h h10 h20 h0 t h5 h14
  have h22 : ¬ p false 4 5 := fun t => c566 h h10 h20 h0 t h5 h15
  have h23 : ¬ p false 0 2 := fun t => c344 h h20 t h4 h14 h5 h9
  exact c1484 h h23 _x7 h19 h2 _x4 h21 h22 _x20
theorem c12267 (_x3 : p false 0 3) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c232 h _x4 _x3 _x8 t _x15 _x13
  have h1 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 _x8 t _x13 _x15
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c5329 h t _x3 h0 _x1 _x16 _x5 _x15 h1 _x6 _x21 _x7)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c1324 h _x1 _x7 h1 h0 _x5 _x14 t _x21)
  exact c694 h _x6 _x3 h2 h3 _x13 _x15
theorem c12268 (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c598 h _x6 _x4 _x16 _x17 _x10 t
  have h1 : ¬ p false 1 4 := fun t => c590 h _x6 _x4 t _x10 _x17 _x18
  exact c1324 h _x1 _x7 h1 h0 _x5 _x14 _x19 _x21
theorem c12269 (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 2 5 := fun t => c12262 h t _x36 _x1 _x20 _x7 _x29 _x27
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c12266 h t _x37 _x5 _x36 _x1 _x20 _x7 _x29 _x27)
  have h12 : ¬ p false 5 6 := fun t => c594 h h9 h11 h10 h8 h4 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c389 h t h5 h7 h2 h13 h6
  have h15 : ¬ p true 2 4 := fun t => c385 h h0 h5 h7 t h6 h13
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c12267 h t h16 h12 h11 h10 _x5 h1 h3 _x1 _x7 h8 h9
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c269 h h18 h5 h7 h2 h13 t
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c602 h h9 h11 t h4 h8 h20
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h23 : ¬ p false 3 5 := fun t => c12268 h t h21 h20 h12 h11 h10 _x5 h1 h4 _x1 _x7 h9
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c17 h h23 t)
  have h25 : ¬ p false 2 3 := fun t => c12057 h h3 h12 h10 _x5 t h11 h23 _x1 h6 _x7 h8 h9
  have h26 : ¬ p true 1 4 := fun t => c525 h h18 h5 t h6 h13 h24
  have h27 : ¬ p true 1 6 := fun t => c545 h h18 h5 t h6 h22 h24
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  exact c8241 h h27 h26 _x27 h28 h15 h5 h19 _x36 h7 h14 h0
theorem c12271 (_x24 : ¬ p true 0 3) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c1755 h _x24 _x29 t _x38 _x27 _x32 _x36 _x42)
  have h5 : ¬ p true 4 5 := fun t => c23 h _x26 _x22 _x28 h4 _x37 t
  have h6 : ¬ p true 1 4 := fun t => c51 h _x26 _x22 t _x37 h4 _x35
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  exact c550 h h2 h3 h1 h8 h7 h0
theorem c12272 (_x4 : ¬ p false 0 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : ¬ p true 3 5 := fun t => c31 h h7 h3 h4 h1 t _x37
  have h9 : ¬ p true 5 6 := fun t => c389 h h7 h3 h4 h1 t _x41
  have h10 : ¬ p true 1 6 := fun t => c487 h h0 h7 _x41 t h4 h1
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c12271 h t h10 h9 h8 _x37 h0 h1 _x36 h3 h4 _x29 _x27)
  have h15 : ¬ p true 4 5 := fun t => c33 h h14 h3 h4 h1 t _x37
  have h16 : ¬ p true 1 4 := fun t => c123 h h0 h14 _x37 t h4 h1
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : ¬ p false 2 4 := fun t => c814 h h13 h5 h11 h17 t h2
  have h20 : ¬ p false 2 3 := fun t => c800 h h18 h5 t h2 h12 h17
  have h21 : ¬ p false 0 3 := fun t => c550 h h6 t h5 h18 h17 h12
  exact c936 h _x1 h21 _x4 _x5 _x7 h20 h19 _x14
theorem c12274 (_x32 : p true 1 6) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 3 5 := fun t => c767 h _x32 h3 h1 t _x37 _x41
  have h5 : ¬ p true 2 4 := fun t => c423 h h0 h2 _x32 _x41 t h1
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : ¬ p false 5 6 := fun t => c696 h _x4 _x3 h6 t _x15 h7
  have h9 : ¬ p false 1 6 := fun t => c232 h _x4 _x3 _x8 t _x15 h7
  have h10 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 _x8 t h7 _x15
  have h11 : ¬ p false 4 5 := fun t => c694 h _x6 _x3 h6 t h7 _x15
  exact c1324 h _x1 _x7 h10 h9 _x5 _x14 h11 h8
theorem c12275 (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12272 h t _x37 _x5 _x14 _x36 _x1 _x41 _x7 _x29 _x27)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h9 : ¬ p true 1 6 := fun t => c12274 h t h8 h0 _x37 _x5 _x14 h3 _x1 _x41 _x7 h6 h7
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c232 h h0 h8 h6 h10 h3 t
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c27 h h1 h4 h5 h12 _x37 t
  have h14 : ¬ p true 5 6 := fun t => c385 h h1 h4 h5 h12 _x41 t
  exact c12271 h _x24 h9 h14 h13 _x37 h1 h2 _x36 h4 h5 _x29 _x27
theorem c12276 (_x5 : ¬ p false 0 5) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c12262 h t _x36 _x1 _x20 _x7 _x29 _x27
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c12269 h t _x5 _x36 _x1 _x20 _x7 _x29 _x27)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c12272 h t h10 _x5 h0 _x36 _x1 h5 _x7 _x29 _x27)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c12275 h t h10 _x5 h0 _x36 _x1 h5 _x7 _x29 _x27)
  have h13 : ¬ p true 4 5 := fun t => c33 h h12 h4 h6 h1 t h10
  have h14 : ¬ p true 1 4 := fun t => c123 h h9 h12 h10 t h6 h1
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : ¬ p false 3 6 := fun t => c602 h h8 h11 h15 h3 h7 t
  have h18 : ¬ p false 2 3 := fun t => c252 h h8 h11 h16 h7 t h2
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : ¬ p true 5 6 := fun t => c269 h h12 h4 h6 h1 t h19
  have h22 : ¬ p true 2 4 := fun t => c149 h h12 h4 h6 t h5 h19
  have h23 : ¬ p true 1 6 := fun t => c367 h h9 h12 h19 t h6 h1
  have h24 : ¬ p true 0 4 := fun t => c145 h t h4 h6 h20 h19 h5
  exact c1855 h h24 h14 h22 h13 _x27 h23 _x36 h21
theorem c12277 (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x31 : ¬ p true 1 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 3 := fun t => c372 h _x6 _x5 _x10 h1 t _x15
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : ¬ p true 5 6 := fun t => c389 h h7 _x22 h6 h4 t h5
  have h9 : ¬ p true 3 6 := fun t => c145 h h7 _x22 h6 h3 t h5
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c342 h _x5 t _x15 h10 h1 _x10
  have h12 : ¬ p false 1 4 := fun t => c612 h _x6 _x5 _x10 t h0 h10
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c1484 h h11 _x7 h2 _x14 _x4 h12 t _x20)
  have h15 : ¬ p false 1 6 := fun t => c620 h _x6 _x5 h14 h0 h1 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c237 h h7 t h3 h6 h16 h5
  have h18 : ¬ p true 0 5 := fun t => c487 h t h7 h5 h16 h6 h4
  have h19 : ¬ p true 4 5 := fun t => c425 h h13 _x22 h16 h5 t h4
  exact c1699 h h17 _x29 _x37 h9 h18 _x31 h19 h8
theorem c12279 (_x30 : p true 1 4) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c594 h _x6 _x4 _x16 _x8 _x10 t
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 2 3 := fun t => c372 h _x6 _x5 _x10 _x8 t _x15
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 3 5 := fun t => c749 h _x30 h6 h3 t h1 h5
  have h8 : ¬ p true 0 2 := fun t => c405 h t _x22 _x30 h5 h1 h4
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : ¬ p false 2 4 := fun t => c736 h _x6 _x5 h9 _x16 t _x15
  have h12 : ¬ p false 1 6 := fun t => c598 h _x6 _x4 _x16 h9 _x10 t
  have h13 : ¬ p false 3 6 := fun t => c342 h _x5 h10 _x15 t _x8 _x10
  exact c1562 h _x7 h2 h11 _x14 h12 h13 _x20 h0
theorem c12280 (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x31 : ¬ p true 1 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 2 3 := fun t => c372 h _x6 _x5 _x10 h0 t _x15
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c12277 h t _x37 _x5 _x14 _x31 _x15 _x10 _x22 _x20 _x7 _x29 _x6)
  have h8 : ¬ p false 5 6 := fun t => c594 h _x6 h7 h6 h0 _x10 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c12279 h t h7 h6 _x5 _x14 _x15 _x10 _x22 _x20 _x7 h0 _x6
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c612 h _x6 _x5 _x10 h11 h6 t
  have h13 : ¬ p false 2 4 := fun t => c492 h _x6 _x5 _x10 h11 t _x15
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c1562 h _x7 h1 h13 _x14 t h12 _x20 h8)
  have h17 : ¬ p false 3 5 := fun t => c598 h _x6 h7 h6 t _x10 h16
  have h18 : ¬ p false 4 5 := fun t => c620 h _x6 _x5 t h6 h0 h16
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h21 : ¬ p true 0 3 := fun t => c269 h t _x22 h5 h3 h9 h14
  exact c3025 h _x29 h21 h7 h19 h9 h15 h14 h4 h20 h6 h3 h2
theorem c12281 (_x16 : p false 3 4) (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c612 h _x6 _x5 _x10 t _x16 _x18
  have h1 : ¬ p false 4 5 := fun t => c620 h _x6 _x5 t _x16 _x8 _x11
  exact c1484 h _x2 _x7 _x12 _x14 _x4 h0 h1 _x20
theorem c12282 (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c12281 h t _x11 _x2 _x18 _x4 _x12 _x5 _x14 _x10 _x20 _x7 _x8 _x6
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c6864 h _x12 _x14 _x20 _x7 t h0 _x4 _x5 _x18 _x8 _x10)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c1485 h _x2 _x7 _x12 _x14 _x4 t h0 _x20)
  exact c618 h _x6 _x5 h1 h2 _x8 _x18
theorem c12283 (_x4 : ¬ p false 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c372 h _x6 _x5 _x10 _x8 t _x15
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p true 3 6 := fun t => c145 h h4 _x22 h3 h1 t h2
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c342 h _x5 t _x15 h6 _x8 _x10
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c189 h h8 _x22 t h2 _x37 h1
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  exact c12282 h h10 h7 _x6 h6 _x4 h0 _x5 _x14 _x10 _x20 _x7 _x8
theorem c12284 (_x16 : p false 3 4) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 2 5 := fun t => c12262 h t _x36 _x1 _x20 _x7 _x29 _x27
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c12276 h t _x36 _x1 _x20 _x7 _x29 _x27)
  have h7 : ¬ p true 1 5 := fun t => c12232 h t _x36 _x1 _x20 _x7 _x29 _x27
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c12280 h t h6 h5 h7 h4 h3 h2 _x20 _x7 _x29 h0)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c12283 h t h8 h6 h5 h4 h3 h2 _x20 _x7 h1 h0)
  have h10 : ¬ p false 2 3 := fun t => c372 h h0 h6 h3 h1 t h4
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p false 5 6 := fun t => c594 h h0 h9 _x16 h1 h3 t
  have h16 : ¬ p true 1 4 := fun t => c12279 h t h9 _x16 h6 h5 h4 h3 h2 _x20 _x7 h1 h0
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : ¬ p true 0 4 := fun t => c389 h t h2 h14 h12 h17 h13
  have h20 : ¬ p false 3 6 := fun t => c612 h h0 h6 h3 h18 _x16 t
  have h21 : ¬ p false 2 4 := fun t => c492 h h0 h6 h3 h18 t h4
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c1562 h _x7 h10 h21 h5 t h20 _x20 h15)
  have h24 : ¬ p true 0 3 := fun t => c269 h t h2 h14 h12 h17 h22
  have h25 : ¬ p true 0 5 := fun t => c265 h t h2 h14 h11 h22 h17
  have h26 : ¬ p false 3 5 := fun t => c598 h h0 h9 _x16 t h3 h23
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c887 h h24 h19 h25 _x27 _x29 h16 h7 t)
  have h28 : p true 3 5 := Classical.byContradiction (fun t => c17 h h26 t)
  exact c767 h h27 h14 h12 h28 h8 h13
theorem c12285 (_x32 : p true 1 6) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c835 h _x32 _x30 _x37 _x33 _x35 t
  have h1 : ¬ p true 0 2 := fun t => c189 h t _x22 _x32 _x41 _x37 _x33
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  exact c344 h _x3 h3 _x15 h2 _x10 _x8
theorem c12286 (_x42 : p true 5 6) (_x11 : p false 1 6) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 5 := fun t => c749 h h0 h4 h1 t _x42 h3
  have h6 : ¬ p true 3 6 := fun t => c775 h h0 h4 h2 _x42 t _x37
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  exact c11940 h _x10 _x9 _x11 _x12 _x20 _x15 h8 _x4 _x14 _x7 _x3 h7 _x6
theorem c12287 (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 1 6 := fun t => c12285 h t h3 _x3 _x37 h0 h1 _x15 _x10 _x22 h2 _x8
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c12286 h t h5 _x9 _x3 _x4 _x37 _x12 _x14 _x15 _x10 _x20 _x7 _x6
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c344 h _x3 t _x15 h7 _x10 _x8
  have h9 : ¬ p false 4 5 := fun t => c560 h _x4 _x3 _x8 h5 h7 t
  exact c1482 h h8 _x7 _x12 _x14 _x9 _x16 h9 _x20
theorem c12288 (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 3 5 := fun t => c767 h h3 h2 h0 t _x37 h1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c586 h _x6 _x4 _x9 _x8 h5 t
  have h7 : ¬ p false 3 6 := fun t => c590 h _x6 _x4 _x9 _x10 h5 t
  exact c1562 h _x7 _x12 _x13 _x14 _x11 h7 _x20 h6
theorem c12289 (_x32 : p true 1 6) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c767 h _x32 _x28 _x35 t _x37 _x41
  have h1 : ¬ p true 0 2 := fun t => c189 h t _x22 _x32 _x41 _x37 _x33
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  exact c338 h _x5 h3 _x15 _x11 _x8 h2
theorem c12290 (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x11 : p false 1 6) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 0 4 := fun t => c389 h t _x22 _x28 _x35 _x42 _x41
  have h2 : ¬ p true 0 5 := fun t => c385 h t _x22 _x28 _x34 _x41 _x42
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c887 h _x24 h1 h2 _x27 _x29 t _x31 _x32)
  have h4 : ¬ p true 3 5 := fun t => c749 h h3 _x28 _x33 t _x42 _x41
  have h5 : ¬ p true 0 2 := fun t => c405 h t _x22 h3 _x41 _x42 _x35
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  exact c338 h _x5 h7 _x15 _x11 h0 h6
theorem c12291 (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c12284 h t _x36 _x1 _x20 _x7 _x29 _x27
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 2 5 := fun t => c12262 h t _x36 _x1 _x20 _x7 _x29 _x27
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c12276 h t _x36 _x1 _x20 _x7 _x29 _x27)
  have h8 : ¬ p true 1 5 := fun t => c12232 h t _x36 _x1 _x20 _x7 _x29 _x27
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c12280 h t h7 h6 h8 h5 h4 h3 _x20 _x7 _x29 h1)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c12283 h t h9 h7 h6 h5 h4 h3 _x20 _x7 h2 h1)
  have h11 : ¬ p false 2 3 := fun t => c372 h h1 h7 h4 h2 t h5
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c12287 h t h16 h0 h10 h9 h11 h6 h5 h4 h3 _x20 _x7 h2 h1)
  have h18 : ¬ p false 2 4 := fun t => c492 h h1 h7 h4 h17 t h5
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c12288 h t h18 h17 h10 h9 h11 h6 h4 _x20 _x7 h2 h1)
  have h21 : ¬ p true 1 6 := fun t => c12289 h t h20 h9 h12 h7 h13 h5 h3 h14 h15 h2
  have h22 : ¬ p true 5 6 := fun t => c12290 h t h21 h20 h19 _x24 h12 h7 h13 h8 h5 h3 h14 h15 _x29 _x27
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h24 : ¬ p false 3 5 := fun t => c586 h h1 h10 h17 h2 t h23
  have h25 : ¬ p false 3 6 := fun t => c588 h h7 h10 h17 h2 t h23
  have h26 : ¬ p false 4 5 := fun t => c560 h h10 h16 h2 h20 h23 t
  have h27 : p true 3 5 := Classical.byContradiction (fun t => c17 h h24 t)
  have h28 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h29 : p true 4 5 := Classical.byContradiction (fun t => c19 h h26 t)
  have h30 : ¬ p true 0 4 := fun t => c31 h t h3 h15 h13 h27 h9
  have h31 : ¬ p true 0 5 := fun t => c27 h t h3 h15 h19 h9 h27
  have h32 : ¬ p true 1 4 := fun t => c769 h t h15 h13 h27 h28 h14
  exact c3021 h h21 h30 h31 _x27 h32 _x29 _x24 h28 h14 h29 h12
theorem c12292 (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p true 1 5 := fun t => c12232 h t _x36 _x1 _x20 _x7 _x29 _x27
  have h8 : ¬ p false 2 5 := fun t => c12262 h t _x36 _x1 _x20 _x7 _x29 _x27
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c12276 h t _x36 _x1 _x20 _x7 _x29 _x27)
  have h11 : ¬ p false 2 3 := fun t => c372 h h5 h10 h0 h4 t h6
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c12280 h t h10 h8 h7 h6 h0 h1 _x20 _x7 _x29 h5)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c12283 h t h12 h10 h8 h6 h0 h1 _x20 _x7 h4 h5)
  have h14 : ¬ p false 3 4 := fun t => c12284 h t _x36 _x1 _x20 _x7 _x29 _x27
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c12291 h t _x36 _x1 _x20 _x7 _x29 _x27)
  have h16 : ¬ p true 4 5 := fun t => c33 h h15 h1 h3 h9 t h12
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c602 h h5 h13 h17 h0 h4 t
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c149 h h15 h1 h3 t h2 h19
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c480 h h10 h13 h21 h6 t h0
  have h23 : ¬ p false 1 4 := fun t => c492 h h5 h10 h0 t h21 h6
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c1230 h _x1 _x7 h23 h22 t h11 h14 h18)
  exact c12287 h h23 h24 h14 h13 h12 h11 h8 h6 h0 h1 _x20 _x7 h4 h5
theorem c12293 (_x4 : ¬ p false 0 4) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 4 5 := fun t => c391 h h5 h3 _x28 _x36 h4 t
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h10 : ¬ p false 2 4 := fun t => c12252 h t _x11 h7 _x4 h2 _x5 _x3 _x15 _x10 _x1 _x20 h8
  have h11 : ¬ p true 2 5 := fun t => c487 h h5 h9 h4 h0 _x28 t
  have h12 : ¬ p true 2 3 := fun t => c237 h h9 h1 t _x28 h0 h4
  have h13 : ¬ p true 1 5 := fun t => c489 h h5 h9 h4 _x36 _x28 t
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h15 : ¬ p true 3 6 := fun t => c247 h h9 h1 t h0 _x28 h14
  have h16 : ¬ p true 5 6 := fun t => c385 h h5 h3 _x28 h14 h4 t
  exact c1687 h _x29 h12 _x37 h15 h13 h11 h6 h16
theorem c12294 (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 4 5 := fun t => c391 h h4 h1 h2 _x36 h3 t
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 0 3 := fun t => c350 h _x6 t h7 _x10 _x14 _x15
  have h9 : ¬ p false 1 6 := fun t => c806 h t h7 h0 h6 _x14 _x15
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c12293 h t h9 h8 _x15 _x37 _x5 _x36 _x10 _x1 _x20 h2 _x29)
  have h11 : ¬ p false 1 4 := fun t => c470 h _x6 h10 t _x10 _x14 _x15
  have h12 : ¬ p false 3 5 := fun t => c718 h _x6 h10 h0 t _x14 _x15
  have h13 : ¬ p false 2 3 := fun t => c12060 h _x5 _x14 t h10 h12 _x1 h3 _x7 h7 _x6
  have h14 : ¬ p false 3 6 := fun t => c602 h _x6 h10 h6 _x10 h7 t
  exact c1229 h _x1 _x7 h11 h9 h8 h13 h12 h14
theorem c12295 (_x24 : ¬ p true 0 3) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1707 h _x24 _x29 t _x37 _x31 _x35 _x40 _x42)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1697 h _x24 _x29 _x37 t _x31 _x35 _x40 _x42)
  exact c145 h _x25 _x22 _x28 h0 h1 _x41
theorem c12296 (_x30 : p true 1 4) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 _x32 _x28 t
  have h1 : ¬ p true 1 5 := fun t => c489 h _x26 _x25 _x41 _x36 _x28 t
  have h2 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 _x28 _x36 _x41 t
  have h3 : ¬ p true 5 6 := fun t => c469 h _x26 _x25 _x30 _x28 _x36 t
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c12295 h t h3 h0 h1 _x25 _x37 h2 _x22 _x41 _x28 _x29)
  have h5 : ¬ p true 2 3 := fun t => c237 h _x25 h4 t _x28 _x32 _x41
  have h6 : ¬ p true 3 6 := fun t => c249 h _x25 h4 t _x36 _x28 _x30
  exact c1687 h _x29 h5 _x37 h6 h1 h0 h2 h3
theorem c12297 (_x3 : p false 0 3) (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c550 h _x6 _x3 _x8 _x9 _x19 t
  have h1 : ¬ p false 0 2 := fun t => c104 h _x3 t _x14 _x19 _x9 _x8
  exact c1124 h _x1 h1 _x4 _x5 _x11 _x15 _x20 h0
theorem c12298 (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x37 : ¬ p true 3 4) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p true 1 5 := fun t => c489 h h0 h2 h1 _x36 _x28 t
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 4 5 := fun t => c391 h h0 h4 _x28 _x36 h1 t
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : ¬ p true 2 5 := fun t => c487 h h0 h2 h1 h8 _x28 t
  have h10 : ¬ p true 1 4 := fun t => c12296 h t h8 h2 _x37 h0 _x36 h4 h1 _x28 _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c12297 h t h11 _x11 _x4 _x15 _x14 h6 _x5 _x1 _x20 h7 _x6
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1119 h _x1 h12 _x4 _x5 _x11 _x15 _x20 t)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c1121 h _x1 h12 _x4 _x5 _x11 _x15 t _x20)
  have h16 : ¬ p true 2 3 := fun t => c237 h h2 h13 t _x28 h8 h1
  have h17 : ¬ p false 2 4 := fun t => c824 h h11 h7 h15 h14 _x14 t
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c247 h h2 h13 t h8 _x28 h18
  have h20 : ¬ p true 5 6 := fun t => c385 h h0 h4 _x28 h18 h1 t
  exact c1687 h _x29 h16 _x37 h19 h3 h9 h5 h20
theorem c12299 (_x30 : p true 1 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c489 h _x26 _x25 _x41 _x36 _x28 t
  have h1 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 _x28 _x36 _x41 t
  have h2 : ¬ p true 2 5 := fun t => c403 h _x26 _x22 _x30 _x41 _x36 t
  have h3 : ¬ p true 5 6 := fun t => c469 h _x26 _x25 _x30 _x28 _x36 t
  have h4 : ¬ p true 2 3 := fun t => c175 h _x24 _x22 _x30 _x41 _x36 t
  have h5 : ¬ p true 3 6 := fun t => c249 h _x25 _x24 t _x36 _x28 _x30
  exact c1687 h _x29 h4 _x37 h5 h0 h2 h1 h3
theorem c12300 (_x12 : p false 2 3) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c842 h _x11 _x9 _x19 _x14 _x12 t
  have h1 : ¬ p false 5 6 := fun t => c834 h _x11 _x9 _x16 _x12 _x14 t
  exact c1117 h _x1 _x3 _x4 _x5 _x15 h0 _x20 h1
theorem c12301 (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c12294 h t _x37 _x14 _x5 _x36 _x10 _x1 _x20 _x7 _x29 _x6
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 4 5 := fun t => c391 h h5 h2 h3 _x36 h4 t
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c12298 h t _x4 h0 _x37 _x14 _x5 _x36 _x1 _x20 h3 _x29 _x6)
  have h10 : ¬ p false 0 3 := fun t => c566 h _x6 t h1 h7 _x10 h9
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c12299 h t h11 h8 _x37 h5 _x36 h2 h4 h3 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c12300 h t h13 h10 h9 _x4 h0 h1 _x14 h7 _x5 _x1 _x20
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c935 h _x1 h10 _x4 _x5 _x7 h14 t h0)
  have h17 : ¬ p true 3 6 := fun t => c145 h h8 h2 h3 h15 t h4
  have h18 : ¬ p false 3 6 := fun t => c852 h h9 _x10 _x14 h16 h1 t
  exact c18 h h18 h17
theorem c12302 (_x37 : ¬ p true 3 4) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 4 5 := fun t => c391 h h3 h0 h1 _x36 h2 t
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p false 2 6 := fun t => c12294 h t _x37 _x14 _x5 _x36 _x10 _x1 _x20 _x7 _x29 _x6
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c12301 h t _x37 _x14 _x5 _x36 _x10 _x1 _x20 _x7 _x29 _x6)
  have h10 : ¬ p false 0 2 := fun t => c98 h h9 t _x14 _x10 h6 h7
  have h11 : ¬ p false 3 6 := fun t => c602 h _x6 h9 h5 _x10 h6 t
  have h12 : ¬ p false 5 6 := fun t => c594 h _x6 h9 h7 h6 _x10 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c1127 h _x1 h10 t _x5 h8 h11 _x20 h12)
  have h15 : ¬ p true 2 4 := fun t => c385 h h3 h0 h1 t h2 h13
  have h16 : ¬ p false 2 4 := fun t => c112 h h9 h14 h6 _x10 _x14 t
  exact c13 h h16 h15
theorem c12303 (_x11 : ¬ p false 1 6) (_x23 : p true 0 2) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x37 : p true 3 4) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 3 6 := fun t => c151 h h1 h0 _x28 _x36 t _x37
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 1 5 := fun t => c489 h h3 h1 h4 _x36 _x28 t
  have h6 : ¬ p true 0 3 := fun t => c153 h t h0 _x28 _x36 h4 _x37
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c391 h h3 h0 _x28 _x36 h4 t
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h12 : ¬ p false 1 4 := fun t => c12297 h h7 t _x11 _x4 _x15 _x14 h9 _x5 _x1 _x20 h10 _x6
  have h13 : ¬ p true 2 3 := fun t => c189 h _x23 h0 h11 h4 _x37 t
  have h14 : ¬ p true 2 5 := fun t => c487 h h3 h1 h4 h11 _x28 t
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c1702 h h6 _x29 h13 h2 h5 h14 h8 t)
  exact c469 h h3 h1 h15 _x28 _x36 h16
theorem c12304 (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c12302 h t _x14 _x5 _x36 _x10 _x1 _x20 _x7 _x29 _x6)
  have h5 : ¬ p true 0 3 := fun t => c153 h t h2 h3 _x36 h1 h4
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c350 h _x6 h6 h0 _x10 _x14 t
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 4 5 := fun t => c391 h h8 h2 h3 _x36 h1 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h12 : ¬ p true 3 6 := fun t => c151 h h11 h2 h3 _x36 t h4
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c330 h _x6 t _x14 _x10 h0 h13
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c663 h h8 h15 _x36 h1 h4 t
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c12303 h t h15 _x4 h7 h4 _x14 _x5 _x36 _x1 _x20 h3 _x29 _x6)
  have h19 : ¬ p false 3 4 := fun t => c566 h _x6 h6 t h10 _x10 h18
  have h20 : ¬ p false 2 3 := fun t => c358 h _x6 h6 t _x14 _x10 h18
  have h21 : ¬ p false 1 4 := fun t => c574 h _x6 h6 h17 h10 t h18
  exact c1480 h h14 _x7 h20 h7 _x4 h21 h19 _x20
theorem c12305 (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c7094 h _x25 _x27 _x34 _x28 _x32 _x38 _x23 t _x41 _x40 _x26 _x24
  exact c2 h h0 _x23
theorem c12306 (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 4 5 := fun t => c391 h h4 h0 h1 h3 h2 t
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c12302 h t _x14 _x5 h3 h7 _x1 _x20 _x7 _x29 h9)
  have h11 : ¬ p true 0 3 := fun t => c153 h t h0 h1 h3 h2 h10
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c12304 h t _x14 _x5 h3 h7 _x1 _x20 _x7 _x29 h9)
  have h14 : ¬ p false 3 6 := fun t => c602 h h9 h13 h6 h7 h8 t
  have h15 : ¬ p false 2 4 := fun t => c112 h h13 h12 h8 h7 _x14 t
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : ¬ p true 3 5 := fun t => c271 h h4 h0 h1 h3 h16 t
  have h19 : ¬ p true 0 4 := fun t => c151 h t h0 h1 h3 h16 h10
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h21 : ¬ p false 1 6 := fun t => c604 h h9 h13 h6 h20 h8 t
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : ¬ p true 0 2 := fun t => c185 h t h0 h22 h16 h10 h17
  exact c12305 h h22 h11 h4 h17 h18 h19 h23 h1 _x27 h2 h5
theorem c12307 (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p true 1 6 := fun t => c487 h h1 h4 _x41 t h3 h0
  have h6 : ¬ p true 5 6 := fun t => c389 h h4 h2 h3 h0 t _x41
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h9 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 _x19 _x10 h7
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c6900 h _x7 h9 _x5 _x9 _x10 t h8 _x14 _x4 _x1 _x16)
  have h11 : ¬ p false 2 6 := fun t => c804 h _x10 _x8 _x16 h10 t h8
  have h12 : ¬ p false 2 3 := fun t => c790 h h7 _x8 t h10 _x19 h8
  exact c934 h _x1 h9 _x4 _x5 _x7 h12 _x14 h11
theorem c12308 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 1 4 := fun t => c403 h h0 h1 t _x41 _x36 h2
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 4 5 := fun t => c391 h h0 h1 h5 _x36 _x41 t
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c12307 h t _x16 h4 _x14 h7 _x5 _x10 _x1 _x41 _x7 h8 _x6)
  have h10 : ¬ p false 3 6 := fun t => c602 h _x6 h9 h7 _x10 h8 t
  have h11 : ¬ p false 5 6 := fun t => c594 h _x6 h9 _x16 h8 _x10 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : ¬ p true 3 5 := fun t => c271 h h0 h1 h5 _x36 h12 t
  have h15 : ¬ p true 2 4 := fun t => c385 h h0 h1 h5 t _x41 h13
  have h16 : ¬ p true 0 4 := fun t => c389 h t h1 h5 h2 h13 _x41
  have h17 : ¬ p true 2 3 := fun t => c265 h h0 h1 h5 t h12 h13
  have h18 : ¬ p true 0 3 := fun t => c269 h t h1 h5 h2 h13 h12
  exact c1661 h h18 _x29 h17 h14 h16 h3 h15 h6
theorem c12309 (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 4 5 := fun t => c391 h h7 h2 h4 h0 h3 t
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c12306 h t _x5 _x1 _x20 _x7 _x29 _x27
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c403 h h7 h2 t h3 h0 h11
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c12308 h t h10 _x5 h0 h1 _x1 h3 _x7 _x29 h6
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c153 h t h2 h4 h0 h3 h15
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c550 h h6 h17 h5 h13 h9 t
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c385 h h7 h2 h4 t h3 h19
  have h21 : ¬ p true 0 4 := fun t => c389 h t h2 h4 h11 h19 h3
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h23 : ¬ p false 0 2 := fun t => c96 h h17 t h22 h9 h1 h5
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h25 : ¬ p true 3 5 := fun t => c663 h h7 h24 h0 h3 h15 t
  have h26 : ¬ p true 2 3 := fun t => c625 h h7 h24 t h15 h3 h19
  exact c1661 h h16 _x29 h26 h25 h21 h12 h20 h8
theorem c12310 (_x26 : p true 0 5) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 _x28 _x36 _x41 t
  have h1 : ¬ p true 1 5 := fun t => c489 h _x26 _x25 _x41 _x36 _x28 t
  have h2 : ¬ p true 2 5 := fun t => c403 h _x26 _x22 _x30 _x41 _x36 t
  have h3 : ¬ p true 5 6 := fun t => c469 h _x26 _x25 _x30 _x28 _x36 t
  have h4 : ¬ p true 0 3 := fun t => c12299 h _x30 t _x25 _x37 _x26 _x36 _x22 _x41 _x28 _x29
  exact c12295 h h4 h3 h2 h1 _x25 _x37 h0 _x22 _x41 _x28 _x29
theorem c12311 (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c1710 h _x24 _x29 _x33 _x37 _x26 t _x35 _x42)
  have h4 : ¬ p false 0 2 := fun t => c322 h _x6 t h2 h1 _x10 h0
  have h5 : ¬ p true 0 2 := fun t => c413 h t _x22 h3 _x40 _x41 _x36
  exact c2 h h4 h5
theorem c12312 (_x40 : p true 4 5) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 5 6 := fun t => c393 h _x25 _x22 _x28 _x36 t _x40
  have h2 : ¬ p true 2 5 := fun t => c421 h _x25 _x22 _x32 _x36 t _x40
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12311 h t h2 h1 _x40 _x24 _x26 _x37 _x36 _x10 _x22 _x41 _x29 _x6)
  have h4 : ¬ p true 3 6 := fun t => c145 h _x25 _x22 _x28 h3 t _x41
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c1700 h _x24 _x29 _x37 h4 _x26 t h2 h1)
  have h7 : ¬ p false 0 2 := fun t => c330 h _x6 t _x14 _x10 h0 h5
  have h8 : ¬ p true 0 2 := fun t => c413 h t _x22 h6 _x40 _x41 _x36
  exact c2 h h7 h8
theorem c12313 (_x31 : p true 1 5) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 _x31 _x42 _x41
  have h1 : ¬ p true 2 4 := fun t => c415 h _x25 _x22 _x31 _x42 _x36 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c94 h _x5 h2 h3 _x16 _x8 _x10
theorem c12314 (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c12207 h _x24 _x40 t _x37 _x26 _x35 _x25 _x22 _x41 _x28 _x29)
  have h3 : ¬ p true 1 5 := fun t => c12313 h t h2 _x25 h0 _x5 _x36 _x10 _x22 _x41 _x28 h1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c1701 h _x24 _x29 _x37 t _x26 h3 _x35 _x40)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c1711 h _x24 _x29 t _x37 _x26 h3 _x35 _x40)
  exact c145 h _x25 _x22 _x28 h5 h4 _x41
theorem c12315 (_x40 : ¬ p true 4 5) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c12314 h t _x40 _x24 _x26 _x25 _x37 _x5 _x36 _x10 _x22 _x41 _x28 _x29)
  have h1 : ¬ p true 1 5 := fun t => c409 h _x25 _x22 t h0 _x36 _x41
  have h2 : ¬ p true 5 6 := fun t => c389 h _x25 _x22 _x28 h0 t _x41
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c1709 h _x24 _x29 t _x37 _x26 h1 _x40 h2)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c1699 h _x24 _x29 _x37 t _x26 h1 _x40 h2)
  exact c145 h _x25 _x22 _x28 h3 h4 _x41
theorem c12316 (_x24 : ¬ p true 0 3) (_x9 : ¬ p false 1 4) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 0 5 := fun t => c12310 h t h3 h2 _x37 _x36 _x22 h1 h0 _x29
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : ¬ p false 2 6 := fun t => c350 h _x6 h7 h6 _x10 _x14 t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c12315 h t _x24 _x29 h4 h2 _x37 _x5 _x36 _x10 _x22 h1 h0)
  have h10 : ¬ p true 5 6 := fun t => c393 h h2 _x22 h0 _x36 t h9
  have h11 : ¬ p true 1 6 := fun t => c12312 h h9 t _x24 h4 _x14 h2 _x37 _x36 _x10 _x22 h1 h0 _x29 _x6
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : ¬ p false 0 2 := fun t => c336 h h7 t _x14 h12 h13 h6
  have h15 : ¬ p false 4 5 := fun t => c620 h _x6 _x5 t h5 h6 h13
  have h16 : ¬ p false 2 3 := fun t => c358 h _x6 h7 t _x14 _x10 h13
  exact c1479 h h14 _x7 h16 h8 _x4 _x9 h15 _x20
theorem c12317 (_x42 : p true 5 6) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c12310 h t _x30 _x25 _x37 _x36 _x22 _x41 _x28 _x29
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 _x28 _x36 _x42 t
  have h4 : ¬ p true 2 5 := fun t => c405 h _x23 _x22 _x30 _x41 _x42 t
  have h5 : ¬ p true 1 5 := fun t => c12313 h t _x42 _x25 h1 _x5 _x36 _x10 _x22 _x41 _x28 h2
  exact c1691 h _x29 _x33 _x37 _x39 h0 h5 h4 h3
theorem c12318 (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c421 h _x25 _x22 _x32 _x36 t _x40
  have h1 : ¬ p true 1 5 := fun t => c413 h _x23 _x22 t _x40 _x41 _x36
  exact c1690 h _x29 _x33 _x37 _x39 _x26 h1 h0 _x42
theorem c12319 (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c12318 h t _x42 _x23 _x32 _x39 _x33 _x26 _x25 _x37 _x36 _x22 _x41 _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c1689 h _x29 _x33 _x37 _x39 _x26 t h0 _x42)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c1688 h _x29 _x33 _x37 _x39 _x26 t h0 _x42)
  exact c453 h _x25 _x23 h2 h1 _x32 _x41
theorem c12320 (_x9 : ¬ p false 1 4) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 0 5 := fun t => c12310 h t h4 h0 _x37 _x36 _x22 h1 h2 _x29
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c12316 h t _x9 _x14 _x4 _x37 _x5 _x36 _x10 _x22 _x20 _x7 _x29 _x6)
  have h7 : ¬ p true 2 3 := fun t => c175 h h6 _x22 h4 h1 _x36 t
  have h8 : ¬ p true 3 6 := fun t => c249 h h0 h6 t _x36 h2 h4
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : ¬ p false 1 6 := fun t => c376 h _x6 _x5 _x14 h9 h3 t
  have h12 : ¬ p false 0 2 := fun t => c330 h _x6 t _x14 _x10 h3 h10
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : ¬ p true 5 6 := fun t => c12317 h t h14 h8 h7 h4 h0 _x37 _x5 _x36 _x10 _x22 h1 h2 _x29
  exact c12319 h h15 h14 _x29 h13 h8 h7 h5 h0 _x37 _x36 _x22 h1
theorem c12321 (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c12320 h t _x14 _x4 _x37 _x5 _x36 _x10 h2 _x20 _x7 _x29 _x6)
  have h7 : ¬ p false 3 6 := fun t => c612 h _x6 _x5 _x10 h6 h1 t
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c145 h h0 h2 h4 t h8 h3
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c372 h _x6 _x5 _x10 h5 h10 t
  have h12 : ¬ p false 1 6 := fun t => c376 h _x6 _x5 _x14 h10 h5 t
  have h13 : ¬ p false 0 2 := fun t => c86 h _x5 t h10 h1 h6 _x10
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c1136 h _x1 h13 t _x4 h12 h11 h7 _x20)
  have h16 : ¬ p false 2 4 := fun t => c110 h _x5 h15 h5 h6 t _x14
  have h17 : ¬ p false 5 6 := fun t => c562 h _x6 h15 h1 h6 _x10 t
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : ¬ p true 0 3 := fun t => c247 h h0 t h8 h14 h4 h18
  have h21 : ¬ p true 4 5 := fun t => c393 h h0 h2 h4 _x36 h19 t
  have h22 : ¬ p true 0 5 := fun t => c385 h t h2 h4 h18 h3 h19
  exact c12315 h h21 h20 _x29 h22 h0 _x37 _x5 _x36 _x10 h2 h3 h4
theorem c12322 (_x26 : p true 0 5) (_x35 : p true 2 5) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 _x28 _x36 _x41 t
  have h1 : ¬ p true 1 6 := fun t => c487 h _x26 _x25 _x41 t _x28 _x35
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  exact c620 h _x6 _x5 h2 _x16 _x8 h3
theorem c12323 (_x24 : ¬ p true 0 3) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 5 := fun t => c12322 h t h5 h4 h3 _x5 _x36 _x22 h2 h1 h0 _x6
  have h7 : ¬ p true 5 6 := fun t => c389 h h4 _x22 h1 h5 t h2
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c409 h h4 _x22 t h5 _x36 h2
  have h10 : ¬ p false 2 6 := fun t => c12280 h _x37 _x5 _x14 h9 t _x10 _x22 _x20 _x7 _x29 _x6
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c12315 h t _x24 _x29 h6 h4 _x37 _x5 _x36 _x10 _x22 h2 h1)
  have h13 : ¬ p false 1 4 := fun t => c562 h _x6 h11 h3 t _x10 h8
  have h14 : ¬ p true 1 6 := fun t => c421 h h4 _x22 t _x36 h5 h12
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c620 h _x6 _x5 t h3 h0 h15
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c1474 h t _x7 _x14 h10 _x4 h13 h16 _x20)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c1464 h _x7 t _x14 h10 _x4 h13 h16 _x20)
  exact c322 h _x6 h17 h18 h0 _x10 h8
theorem c12324 (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c12323 h t _x14 _x4 _x37 _x5 _x36 _x10 _x22 _x20 _x7 _x29 _x6)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 0 5 := fun t => c12322 h t h6 h5 h4 _x5 _x36 _x22 h3 h2 h1 _x6
  have h8 : ¬ p true 5 6 := fun t => c389 h h5 _x22 h2 h6 t h3
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c409 h h5 _x22 t h6 _x36 h3
  have h11 : ¬ p false 2 6 := fun t => c12280 h _x37 _x5 _x14 h10 t _x10 _x22 _x20 _x7 _x29 _x6
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h13 : ¬ p true 3 6 := fun t => c249 h h5 h0 t _x36 h2 h12
  have h14 : ¬ p true 2 3 := fun t => c175 h h0 _x22 h12 h3 _x36 t
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c1689 h _x29 h14 _x37 h13 h7 h10 t h8)
  have h17 : ¬ p false 0 2 := fun t => c322 h _x6 t h15 h1 _x10 h9
  have h18 : ¬ p true 1 6 := fun t => c421 h h5 _x22 t _x36 h6 h16
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c1474 h h17 _x7 _x14 h11 _x4 _x9 t _x20)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  exact c620 h _x6 _x5 h19 h4 h1 h20
theorem c12325 (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : ¬ p false 2 5 := fun t => c12321 h t _x4 _x37 _x5 _x36 _x10 _x1 _x20 _x7 _x29 _x6
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c409 h h5 h1 t h7 _x36 h2
  have h9 : ¬ p true 5 6 := fun t => c389 h h5 h1 h3 h7 t h2
  have h10 : ¬ p false 2 6 := fun t => c12280 h _x37 _x5 h6 h8 t _x10 h1 _x20 _x7 _x29 _x6
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c12323 h t h6 _x4 _x37 _x5 _x36 _x10 h1 _x20 _x7 _x29 _x6)
  have h13 : ¬ p true 3 5 := fun t => c693 h h5 h12 t h7 _x36 h2
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c12324 h t h6 _x4 _x37 _x5 _x36 _x10 h1 _x20 _x7 _x29 _x6)
  have h16 : ¬ p false 3 6 := fun t => c612 h _x6 _x5 _x10 h15 h0 t
  have h17 : ¬ p false 0 3 := fun t => c562 h _x6 t h0 h15 _x10 h11
  have h18 : ¬ p false 1 6 := fun t => c616 h _x6 _x5 h14 h0 h15 t
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c1136 h _x1 t h17 _x4 h18 h10 h16 _x20)
  have h21 : ¬ p true 2 3 := fun t => c145 h h5 h1 h3 t h19 h2
  have h22 : ¬ p false 2 3 := fun t => c322 h _x6 h20 t h4 _x10 h11
  exact c12 h h22 h21
theorem c12326 (_x25 : p true 0 4) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 5 6 := fun t => c594 h _x6 _x4 h0 h1 _x10 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 _x28 _x36 h3 t
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c620 h _x6 _x5 h5 h0 h1 t
  have h7 : ¬ p false 3 6 := fun t => c602 h _x6 _x4 h5 _x10 h1 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h10 : ¬ p true 2 3 := fun t => c145 h _x25 _x22 _x28 t h9 _x41
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c136 h _x5 _x4 t h11 h1 _x10
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c247 h _x25 t h9 h8 _x28 h13
  have h15 : ¬ p true 0 5 := fun t => c385 h t _x22 _x28 h13 _x41 h3
  exact c12315 h h4 h14 _x29 h15 _x25 _x37 _x5 _x36 _x10 _x22 _x41 _x28
theorem c12327 (_x26 : p true 0 5) (_x42 : p true 5 6) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 _x28 _x36 _x41 t
  have h1 : ¬ p true 2 4 := fun t => c385 h _x26 _x22 _x28 t _x41 _x42
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h4 : ¬ p false 3 6 := fun t => c602 h _x6 _x4 h2 _x10 _x8 t
  have h5 : ¬ p false 2 3 := fun t => c136 h _x5 _x4 h3 t _x8 _x10
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  exact c265 h _x26 _x22 _x28 h7 h6 _x42
theorem c12328 (_x14 : p false 2 5) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 5 6 := fun t => c594 h h1 _x4 _x16 h2 _x10 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p false 0 2 := fun t => c98 h _x4 t _x14 _x10 h2 _x16
  have h6 : ¬ p false 2 4 := fun t => c112 h _x4 h0 h2 _x10 _x14 t
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : ¬ p true 1 4 := fun t => c401 h h7 _x22 t _x40 h4 _x36
  have h10 : ¬ p true 1 5 := fun t => c413 h h7 _x22 t _x40 _x41 _x36
  have h11 : ¬ p true 1 6 := fun t => c429 h h7 _x22 t h4 _x40 h8
  exact c887 h _x24 _x25 _x26 _x27 _x29 h9 h10 h11
theorem c12329 (_x33 : ¬ p true 2 3) (_x34 : p true 2 4) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x40 : p true 4 5) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c990 h _x23 _x25 _x26 _x27 _x29 _x33 _x37 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c991 h _x23 _x25 _x26 _x27 _x29 _x33 _x37 t)
  exact c759 h _x32 _x28 _x34 _x40 h1 h0
theorem c12330 (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c12309 h t _x1 _x20 _x7 _x29 _x27)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c12325 h t _x37 h8 h7 h6 _x1 _x20 _x7 _x29 h1)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 5 6 := fun t => c594 h h1 h9 h10 h2 h6 t
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c12327 h t h12 h9 h8 h7 h6 h5 h4 h3 h2 h1
  have h14 : ¬ p true 0 4 := fun t => c12326 h t h9 _x37 h8 h7 h6 h5 h4 h3 _x29 h1
  have h15 : ¬ p true 0 2 := fun t => c425 h t h5 _x32 h4 _x40 h0
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c94 h h8 h16 t h10 h2 h6
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12329 h t h18 h15 _x32 _x40 h13 h14 _x37 h3 _x29 _x27)
  have h20 : ¬ p true 3 5 := fun t => c747 h _x32 h3 h19 t _x40 h4
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c988 h h15 h14 h13 _x27 _x29 _x37 h20 t)
  have h23 : ¬ p false 1 6 := fun t => c598 h h1 h9 h10 h21 h6 t
  have h24 : ¬ p true 1 4 := fun t => c843 h _x32 t _x40 h0 h19 h22
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  have h26 : ¬ p false 3 6 := fun t => c612 h h1 h8 h6 h25 h10 t
  have h27 : ¬ p false 2 3 := fun t => c88 h h9 h16 t h21 h6 h25
  exact c1562 h _x7 h27 h17 _x14 h23 h26 _x20 h11
theorem c12331 (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c12309 h t _x1 _x20 _x7 _x29 _x27)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c12325 h t _x37 h7 h6 h5 _x1 _x20 _x7 _x29 h0)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 5 6 := fun t => c594 h h0 h8 h9 h1 h5 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c12327 h t h11 h8 h7 h6 h5 h4 h3 h2 h1 h0
  have h13 : ¬ p true 0 4 := fun t => c12326 h t h8 _x37 h7 h6 h5 h4 h3 h2 _x29 h0
  have h14 : ¬ p false 2 5 := fun t => c12328 h t _x40 _x24 h12 h13 h8 h9 h6 h5 h4 h3 _x29 _x27
  have h15 : ¬ p true 1 6 := fun t => c12330 h t h14 _x40 _x37 _x1 _x20 _x7 _x29 _x27
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c598 h h0 h8 h9 t h5 h16
  have h18 : ¬ p false 3 6 := fun t => c600 h h7 h8 h9 t h16 h5
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : ¬ p true 1 4 := fun t => c781 h t h2 h6 h20 h19 _x40
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c887 h _x24 h13 h12 _x27 _x29 h21 t h15)
  have h23 : ¬ p true 2 3 := fun t => c3021 h h15 h13 h12 _x27 h21 _x29 _x24 h20 h3 _x40 t
  have h24 : ¬ p true 2 4 := fun t => c763 h h22 h2 t h3 h20 h19
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h24)
  exact c136 h h7 h8 h26 h25 h1 h5
theorem c12332 (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x40 : ¬ p true 4 5) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 2 := fun t => c98 h _x4 t _x14 _x10 h5 h3
  have h7 : ¬ p false 2 4 := fun t => c112 h _x4 h1 h5 _x10 _x14 t
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c1582 h h6 _x7 t h7 _x11 _x18 _x20 _x21)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h11 : ¬ p false 1 4 := fun t => c132 h _x5 _x4 t h5 h9 _x14
  have h12 : ¬ p true 1 5 := fun t => c417 h h8 _x22 t h2 h4 h10
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : ¬ p true 2 5 := fun t => c405 h h8 _x22 h13 h4 h2 t
  have h15 : ¬ p true 2 3 := fun t => c177 h h8 _x22 h13 h4 h0 t
  exact c1711 h _x24 _x29 h15 _x37 _x26 h12 h14 _x40
theorem c12333 (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c136 h _x5 _x4 t _x12 _x8 _x10
  have h1 : ¬ p false 0 2 := fun t => c84 h _x4 t _x12 _x8 _x10 _x19
  exact c1572 h h1 _x7 h0 _x14 _x11 _x18 _x20 _x21
theorem c12334 (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c12309 h t _x1 _x20 _x7 _x29 _x27)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c12325 h t _x37 h7 h6 h5 _x1 _x20 _x7 _x29 h0)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 5 6 := fun t => c594 h h0 h8 h9 h1 h5 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c12327 h t h11 h8 h7 h6 h5 h4 h3 h2 h1 h0
  have h13 : ¬ p true 4 5 := fun t => c12331 h t _x24 _x37 _x1 _x20 _x7 _x29 _x27
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c620 h h0 h7 h14 h9 h1 t
  have h16 : ¬ p false 3 6 := fun t => c602 h h0 h8 h14 h5 h1 t
  have h17 : ¬ p false 2 5 := fun t => c12332 h t h16 h15 h13 _x24 h12 h10 h8 _x37 h7 h5 h4 _x20 _x7 _x29
  have h18 : ¬ p false 2 3 := fun t => c12333 h t h17 h16 h15 h14 h10 h8 h7 h5 _x20 _x7 h1
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c1562 h _x7 h18 t h17 h15 h16 _x20 h10)
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c1577 h t _x7 h18 h17 h15 h16 _x20 h10)
  exact c94 h h7 h20 h19 h9 h1 h5
theorem c12335 (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c12309 h t _x1 _x20 _x7 _x29 _x27)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c12325 h t _x37 h3 h2 h1 _x1 _x20 _x7 _x29 h0)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 5 6 := fun t => c594 h h0 h4 h5 h7 h1 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c12334 h t _x37 _x1 _x20 _x7 _x29 _x27)
  have h12 : ¬ p true 3 5 := fun t => c273 h h11 h10 h6 h2 h9 t
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c598 h h0 h4 h5 h13 h1 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h17 : ¬ p true 0 5 := fun t => c12327 h t h9 h4 h3 h2 h1 h10 h16 h6 h7 h0
  have h18 : ¬ p true 0 4 := fun t => c12326 h t h4 _x37 h3 h2 h1 h10 h16 h6 _x29 h0
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c12330 h h15 t _x40 _x37 _x1 _x20 _x7 _x29 _x27)
  have h20 : ¬ p false 0 2 := fun t => c98 h h4 t h19 h1 h7 h5
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h22 : ¬ p true 1 4 := fun t => c401 h h21 h10 t _x40 h9 h2
  have h23 : ¬ p true 1 5 := fun t => c413 h h21 h10 t _x40 h16 h2
  have h24 : ¬ p true 2 4 := fun t => c429 h h21 h10 h15 h9 _x40 t
  have h25 : ¬ p true 2 5 := fun t => c425 h h21 h10 h15 h16 _x40 t
  exact c1811 h h18 h22 h24 _x37 h17 h23 h25 h12
theorem c12336 (_x37 : ¬ p true 3 4) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c12309 h t _x1 _x20 _x7 _x29 _x27)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c12325 h t _x37 h0 h1 h2 _x1 _x20 _x7 _x29 h7)
  have h10 : ¬ p false 5 6 := fun t => c594 h h7 h9 h8 h6 h2 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c12326 h t h9 _x37 h0 h1 h2 h3 h4 h5 _x29 h7
  have h13 : ¬ p true 0 5 := fun t => c12327 h t h11 h9 h0 h1 h2 h3 h4 h5 h6 h7
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c12334 h t _x37 _x1 _x20 _x7 _x29 _x27)
  have h15 : ¬ p true 3 5 := fun t => c273 h h14 h3 h5 h1 h11 t
  have h16 : ¬ p true 4 5 := fun t => c12335 h t _x37 _x1 _x20 _x7 _x29 _x27
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c602 h h7 h9 h17 h2 h6 t
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c269 h h14 h3 h5 t h11 h19
  have h21 : ¬ p true 2 4 := fun t => c149 h h14 h3 h5 t h4 h19
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h24 : ¬ p false 0 2 := fun t => c98 h h9 t h22 h2 h6 h8
  have h25 : ¬ p false 2 3 := fun t => c136 h h0 h9 h23 t h6 h2
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c2 h h24 t)
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h28 : ¬ p true 1 4 := fun t => c177 h h26 h3 t h4 h19 h27
  have h29 : ¬ p true 1 5 := fun t => c297 h h26 h3 t h11 h19 h27
  exact c1811 h h12 h28 h21 _x37 h13 h29 h20 h15
theorem c12337 (_x26 : p true 0 5) (_x4 : ¬ p false 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 3 6 := fun t => c151 h h1 _x22 h0 _x36 t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 0 3 := fun t => c153 h t _x22 h0 _x36 h4 _x37
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 h0 _x36 h4 t
  have h9 : ¬ p true 1 5 := fun t => c489 h _x26 h1 h4 _x36 h0 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h11 : ¬ p false 1 4 := fun t => c618 h _x6 _x5 h10 t h7 h3
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c469 h _x26 h1 h12 h0 _x36 t
  have h14 : ¬ p true 2 5 := fun t => c403 h _x26 _x22 h12 h4 _x36 t
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c1702 h h5 _x29 t h2 h9 h14 h8 h13)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : ¬ p true 1 6 := fun t => c179 h h1 _x22 t _x36 h15 _x37
  have h18 : ¬ p true 3 5 := fun t => c727 h _x26 h1 h4 _x36 h15 t
  have h19 : ¬ p false 2 6 := fun t => c350 h _x6 h6 h7 _x10 h16 t
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h22 : ¬ p false 2 3 := fun t => c358 h _x6 h6 t h16 _x10 h20
  exact c12139 h h20 h19 h11 h10 h16 _x4 _x5 h22 h21 _x20 _x7 h7 _x6
theorem c12338 (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x14 : p false 2 5) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x26 : ¬ p true 0 5) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c1705 h _x24 _x29 _x33 _x39 _x26 _x31 t _x42)
  have h3 : ¬ p false 1 6 := fun t => c376 h _x6 _x5 _x14 h1 h0 t
  have h4 : ¬ p true 1 6 := fun t => c421 h _x25 _x22 t _x36 h2 _x40
  exact c11 h h3 h4
theorem c12339 (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c612 h _x6 _x5 _x10 t _x16 _x18
  have h1 : ¬ p false 4 5 := fun t => c620 h _x6 _x5 t _x16 _x8 _x11
  exact c1479 h _x2 _x7 _x12 _x15 _x4 h0 h1 _x20
theorem c12340 (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c12339 h t _x12 _x11 _x2 _x15 _x18 _x4 _x5 _x10 _x20 _x7 _x8 _x6
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1480 h _x2 _x7 _x12 _x15 _x4 t h0 _x20)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c1478 h _x2 _x7 _x12 _x15 _x4 h0 t _x20)
  exact c618 h _x6 _x5 h2 h1 _x8 _x18
theorem c12341 (_x14 : p false 2 5) (_x40 : p true 4 5) (_x4 : ¬ p false 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 5 6 := fun t => c393 h h0 _x22 h1 _x36 t _x40
  have h3 : ¬ p true 0 5 := fun t => c12337 h t _x4 _x37 _x5 _x36 _x10 _x22 _x20 _x7 _x29 _x6
  have h4 : ¬ p true 3 6 := fun t => c151 h h0 _x22 h1 _x36 t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p true 0 3 := fun t => c153 h t _x22 h1 _x36 h6 _x37
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p false 2 6 := fun t => c350 h _x6 h8 h9 _x10 _x14 t
  have h11 : ¬ p false 0 2 := fun t => c330 h _x6 t _x14 _x10 h9 h5
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c413 h h12 _x22 t _x40 h6 _x36
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12338 h t h13 _x14 h2 _x40 h3 h4 h0 h7 _x5 _x36 _x22 _x29 _x6)
  have h15 : ¬ p true 1 6 := fun t => c179 h h0 _x22 t _x36 h14 _x37
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c358 h _x6 h8 t _x14 _x10 h16
  exact c12340 h h17 h16 _x6 h11 h10 h5 _x4 _x5 _x10 _x20 _x7 h9
theorem c12342 (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c612 h _x6 _x5 _x10 t _x16 _x18
  have h1 : ¬ p false 4 5 := fun t => c620 h _x6 _x5 t _x16 _x8 _x11
  exact c1474 h _x2 _x7 _x14 _x15 _x4 h0 h1 _x20
theorem c12343 (_x2 : ¬ p false 0 2) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c12342 h t _x2 _x11 _x15 _x14 _x18 _x4 _x5 _x10 _x20 _x7 _x8 _x6
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1475 h _x2 _x7 _x14 _x15 _x4 t h0 _x20)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c1473 h _x2 _x7 _x14 _x15 _x4 h0 t _x20)
  exact c618 h _x6 _x5 h2 h1 _x8 _x18
theorem c12344 (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c612 h _x6 _x5 _x10 t _x16 _x18
  have h1 : ¬ p false 4 5 := fun t => c620 h _x6 _x5 t _x16 _x8 _x11
  exact c1464 h _x7 _x12 _x14 _x15 _x4 h0 h1 _x20
theorem c12345 (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c12344 h t _x12 _x11 _x15 _x14 _x18 _x4 _x5 _x10 _x20 _x7 _x8 _x6
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c6864 h _x12 _x14 _x20 _x7 t h0 _x4 _x5 _x18 _x8 _x10)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c1465 h _x7 _x12 _x14 _x15 _x4 t h0 _x20)
  exact c618 h _x6 _x5 h1 h2 _x8 _x18
theorem c12346 (_x40 : p true 4 5) (_x4 : ¬ p false 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 3 6 := fun t => c151 h h1 _x22 h0 _x36 t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 5 6 := fun t => c393 h h1 _x22 h0 _x36 t _x40
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 2 5 := fun t => c12341 h t _x40 _x4 _x37 _x5 _x36 _x10 _x22 _x20 _x7 _x29 _x6
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p false 2 6 := fun t => c12283 h _x4 _x37 _x5 h7 t _x10 _x22 _x20 _x7 h4 _x6
  have h10 : ¬ p true 1 6 := fun t => c421 h h1 _x22 t _x36 h8 _x40
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c12343 h t h11 _x6 h9 h7 h3 _x4 _x5 _x10 _x20 _x7 h4)
  have h13 : ¬ p false 2 3 := fun t => c322 h _x6 h12 t h4 _x10 h6
  exact c12345 h h13 h11 _x6 h9 h7 h3 _x4 _x5 _x10 _x20 _x7 h4
theorem c12348 (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c1704 h _x24 _x29 _x33 _x39 _x26 t _x40 _x42)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1703 h _x24 _x29 _x33 _x39 _x26 t _x40 _x42)
  exact c453 h _x25 _x23 h1 h0 _x32 _x41
theorem c12349 (_x32 : p true 1 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 _x28 _x36 t _x37
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c153 h t _x22 _x28 _x36 _x41 _x37
  have h3 : ¬ p true 2 3 := fun t => c179 h _x25 _x22 _x32 _x36 t _x37
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c12348 h t h3 _x32 _x23 _x40 _x26 h0 _x25 h2 _x41 _x29)
  have h6 : ¬ p true 2 5 := fun t => c389 h _x25 _x22 _x28 t h5 _x41
  have h7 : ¬ p true 1 5 := fun t => c12209 h h5 h1 _x5 _x36 _x25 h4 t _x22 _x28 _x6
  exact c1706 h h2 _x29 h3 h0 _x26 h7 h6 _x40
theorem c12350 (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c12346 h t _x4 _x37 _x5 _x36 _x10 _x22 _x20 _x7 _x29 _x6
  have h1 : ¬ p true 0 5 := fun t => c12337 h t _x4 _x37 _x5 _x36 _x10 _x22 _x20 _x7 _x29 _x6
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p true 3 6 := fun t => c151 h h3 _x22 h2 _x36 t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p true 0 3 := fun t => c153 h t _x22 h2 _x36 h6 _x37
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p false 2 6 := fun t => c350 h _x6 h8 h9 _x10 _x14 t
  have h11 : ¬ p false 0 2 := fun t => c330 h _x6 t _x14 _x10 h9 h5
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c12349 h t h12 h0 h1 h3 _x37 _x5 _x36 _x22 h6 h2 _x29 _x6
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c358 h _x6 h8 t _x14 _x10 h14
  exact c12340 h h15 h14 _x6 h11 h10 h5 _x4 _x5 _x10 _x20 _x7 h9
theorem c12351 (_x4 : ¬ p false 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 0 3 := fun t => c153 h t _x22 h1 _x36 h0 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p true 3 6 := fun t => c151 h h4 _x22 h1 _x36 t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c12337 h t _x4 _x37 _x5 _x36 _x10 _x22 _x20 _x7 _x29 _x6
  have h8 : ¬ p true 4 5 := fun t => c12346 h t _x4 _x37 _x5 _x36 _x10 _x22 _x20 _x7 _x29 _x6
  have h9 : ¬ p false 2 5 := fun t => c12350 h t _x4 _x37 _x5 _x36 _x10 _x22 _x20 _x7 _x29 _x6
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p false 2 6 := fun t => c12283 h _x4 _x37 _x5 h9 t _x10 _x22 _x20 _x7 h3 _x6
  have h12 : ¬ p true 1 5 := fun t => c409 h h4 _x22 t h10 _x36 h0
  have h13 : ¬ p true 5 6 := fun t => c389 h h4 _x22 h1 h10 t h0
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c1704 h h2 _x29 t h5 h7 h12 h8 h13)
  have h16 : ¬ p true 1 6 := fun t => c179 h h4 _x22 t _x36 h15 _x37
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c12343 h t h17 _x6 h11 h9 h6 _x4 _x5 _x10 _x20 _x7 h3)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12345 h t h17 _x6 h11 h9 h6 _x4 _x5 _x10 _x20 _x7 h3)
  exact c322 h _x6 h18 h19 h3 _x10 h14
theorem c12352 (_x14 : p false 2 5) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12351 h t _x37 _x5 _x36 _x10 _x22 _x20 _x7 _x29 _x6)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 h2 _x36 t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 4 5 := fun t => c602 h _x6 h0 t _x10 h1 h4
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c393 h _x25 _x22 h2 _x36 t h6
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c588 h _x5 h0 t h1 h4 h8
  have h10 : ¬ p false 3 4 := fun t => c594 h _x6 h0 t h1 _x10 h8
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : ¬ p true 0 5 := fun t => c391 h t _x22 h2 _x36 h11 h6
  have h13 : ¬ p true 0 3 := fun t => c153 h t _x22 h2 _x36 h11 _x37
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c350 h _x6 h14 h1 _x10 _x14 t
  have h16 : ¬ p false 0 2 := fun t => c330 h _x6 t _x14 _x10 h1 h4
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c1477 h h16 _x7 t h15 h9 h10 h5 _x20)
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h19 : ¬ p false 1 6 := fun t => c376 h _x6 _x5 _x14 h17 h1 t
  have h20 : ¬ p true 1 5 := fun t => c413 h h18 _x22 t h6 h11 _x36
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12338 h t h20 _x14 h7 h6 h12 h3 _x25 h13 _x5 _x36 _x22 _x29 _x6)
  exact c179 h _x25 _x22 h21 _x36 h22 _x37
theorem c12353 (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c322 h _x6 _x2 t _x8 _x10 _x21
  have h1 : ¬ p false 2 6 := fun t => c344 h _x3 _x2 t _x21 _x10 _x8
  exact c1462 h _x7 h0 _x14 h1 _x9 _x16 _x19 _x20
theorem c12354 (_x25 : p true 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12351 h t _x37 _x5 _x36 _x10 _x22 _x20 _x7 _x29 _x6)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 0 3 := fun t => c153 h t _x22 h2 _x36 h1 _x37
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 h2 _x36 t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c602 h _x6 h0 t _x10 h5 h7
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c393 h _x25 _x22 h2 _x36 t h9
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c594 h _x6 h0 t h5 _x10 h11
  have h13 : ¬ p false 1 4 := fun t => c588 h _x5 h0 t h5 h7 h11
  have h14 : ¬ p false 2 5 := fun t => c12352 h t _x25 _x37 _x5 _x36 _x10 _x22 _x20 _x7 _x29 _x6
  have h15 : ¬ p false 0 2 := fun t => c12353 h t h14 h13 h12 h11 h8 h4 _x10 _x20 _x7 h5 _x6
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c1482 h h15 _x7 t h14 h13 h12 h8 _x20)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c1472 h h15 _x7 h14 t h13 h12 h8 _x20)
  exact c372 h _x6 _x5 _x10 h5 h16 h17
theorem c12355 (_x11 : ¬ p false 1 6) (_x31 : ¬ p true 1 5) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x4 : p false 0 4) (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 3 6 := fun t => c330 h h0 _x2 _x14 _x10 _x8 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : ¬ p false 2 4 := fun t => c112 h _x4 h3 _x8 _x10 _x14 t
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p false 2 6 := fun t => c350 h h0 h3 _x8 _x10 _x14 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : ¬ p true 2 5 := fun t => c771 h h7 _x28 t _x40 _x37 h2
  have h9 : ¬ p true 3 5 := fun t => c759 h h7 _x28 h5 _x40 t h2
  have h10 : ¬ p true 0 2 := fun t => c185 h t _x22 h7 h2 _x37 h5
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c1090 h h10 _x24 _x25 _x27 _x31 h8 h9 t)
  have h13 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 _x14 h11 _x8 t
  have h14 : ¬ p true 2 3 := fun t => c743 h h7 _x28 t _x37 _x40 h12
  have h15 : ¬ p false 2 3 := fun t => c2077 h _x2 h6 _x11 h13 h4 t h1 h0 _x10 _x16 _x8 _x4
  exact c12 h h15 h14
theorem c12356 (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c153 h t _x22 _x28 _x36 _x41 _x37
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 3 6 := fun t => c330 h h2 _x2 _x14 _x10 _x8 t
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c779 h t _x28 _x36 h4 _x37 _x40
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c12355 h t h5 _x2 _x16 _x40 _x14 _x25 _x4 h0 _x37 _x10 _x22 _x28 _x8 _x27)
  have h7 : ¬ p false 2 3 := fun t => c358 h h2 h1 t _x14 _x10 h6
  have h8 : ¬ p false 5 6 := fun t => c336 h h1 _x2 _x14 t h6 _x8
  have h9 : ¬ p false 3 5 := fun t => c334 h h2 _x2 _x14 t _x8 h6
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  exact c2326 h h10 _x37 h12 h4 _x40 _x41 h11
theorem c12357 (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c189 h _x23 _x22 _x32 _x41 _x37 t
  have h1 : ¬ p true 5 6 := fun t => c429 h _x23 _x22 _x32 t _x40 _x34
  have h2 : ¬ p true 2 5 := fun t => c425 h _x23 _x22 _x32 _x41 _x40 t
  exact c1705 h _x24 _x29 h0 _x39 _x26 _x31 h2 h1
theorem c12358 (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c12309 h t _x1 _x20 _x7 _x29 _x27)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c12336 h t _x1 _x20 _x7 _x29 _x27)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c12351 h t h5 h4 h3 h0 h2 _x20 _x7 _x29 h1)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 4 5 := fun t => c602 h h1 h6 t h0 h7 _x18
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 0 4 := fun t => c12354 h t h5 h4 h3 h0 h2 _x20 _x7 _x29 h1
  have h12 : ¬ p true 0 5 := fun t => c391 h t h2 h10 h3 h9 _x40
  have h13 : ¬ p true 0 3 := fun t => c153 h t h2 h10 h3 h9 h5
  have h14 : ¬ p false 3 4 := fun t => c12328 h _x14 _x40 h13 h12 h11 h6 t h3 h0 h2 h9 _x29 _x27
  have h15 : ¬ p false 0 2 := fun t => c12356 h t h14 _x40 _x14 h11 h6 h5 h3 h0 h2 h9 h10 h7 _x27
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c413 h h16 h2 t _x40 h9 h3
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h19 : ¬ p false 2 6 := fun t => c350 h h1 h18 h7 h0 _x14 t
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c887 h h13 h11 h12 _x27 _x29 t h17 _x32)
  have h22 : ¬ p false 2 3 := fun t => c358 h h1 h18 t _x14 h0 h20
  have h23 : ¬ p true 5 6 := fun t => c401 h h16 h2 h21 _x40 t h3
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c1477 h h15 _x7 h22 h19 t h14 h8 _x20)
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  exact c10301 h h0 h8 h18 h15 h14 h19 h24 h25 _x18 _x7 h22 h4
theorem c12359 (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c185 h _x23 _x22 _x32 t _x37 _x34
  exact c12357 h _x32 h0 _x31 _x23 _x26 _x40 _x34 _x24 _x37 _x22 _x41 _x29
theorem c12360 (_x40 : p true 4 5) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c12336 h t _x1 _x20 _x7 _x29 _x27)
  have h5 : ¬ p true 0 3 := fun t => c153 h t h2 h3 h0 h1 h4
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c12309 h t _x1 _x20 _x7 _x29 _x27)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c12351 h t h4 h10 h0 h8 h2 _x20 _x7 _x29 h9)
  have h12 : ¬ p false 2 4 := fun t => c112 h h11 h6 h7 h8 _x14 t
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c12354 h t h4 h10 h0 h8 h2 _x20 _x7 _x29 h9
  have h15 : ¬ p true 0 5 := fun t => c391 h t h2 h3 h0 h1 _x40
  have h16 : ¬ p false 3 4 := fun t => c12328 h _x14 _x40 h5 h15 h14 h11 t h0 h8 h2 h1 _x29 _x27
  have h17 : ¬ p false 0 2 := fun t => c12356 h t h16 _x40 _x14 h14 h11 h4 h0 h8 h2 h1 h3 h7 _x27
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 1 5 := fun t => c413 h h18 h2 t _x40 h1 h0
  have h20 : ¬ p true 1 6 := fun t => c12359 h t h19 h18 h15 _x40 h13 h5 h4 h2 h1 _x29
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c887 h h5 h14 h15 _x27 _x29 t h19 h20)
  have h22 : ¬ p false 3 6 := fun t => c12358 h h20 t _x40 _x14 _x1 _x20 _x7 _x29 _x27
  have h23 : ¬ p true 3 6 := fun t => c173 h h18 h2 h21 h4 t h0
  exact c18 h h22 h23
theorem c12362 (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c837 h t _x30 _x37 _x33 _x36 _x42
  have h1 : ¬ p true 3 5 := fun t => c787 h _x30 _x28 _x36 _x42 t _x37
  have h2 : ¬ p true 2 5 := fun t => c775 h _x30 _x28 t _x42 _x39 _x37
  exact c1091 h _x23 _x24 _x25 _x27 h0 h2 h1 _x40
theorem c12363 (_x2 : p false 0 2) (_x40 : ¬ p true 4 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 3 6 := fun t => c602 h h0 _x4 h1 _x10 _x8 t
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 0 3 := fun t => c153 h t _x22 _x28 _x36 _x41 _x37
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c112 h _x4 h5 _x8 _x10 _x14 t
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c104 h h5 _x2 _x14 h1 t _x8
  have h9 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t _x8 _x10 h1
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : ¬ p true 0 2 := fun t => c173 h t _x22 h10 _x37 h3 _x36
  have h13 : ¬ p true 5 6 := fun t => c12362 h t h12 h11 h10 h3 _x40 _x25 h4 _x37 _x36 _x28 _x27
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c11658 h h13 t _x25 h12 h4 h3 _x41 _x28 _x40 h7 _x27)
  have h15 : ¬ p true 3 5 := fun t => c769 h h10 _x28 h14 t h3 _x41
  have h16 : ¬ p true 1 5 := fun t => c841 h t h10 _x37 h3 _x36 h14
  exact c1088 h h12 h4 _x25 _x27 h16 h15 _x40 h13
theorem c12364 (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c12309 h t _x1 _x20 _x7 _x29 _x27)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c12336 h t _x1 _x20 _x7 _x29 _x27)
  have h6 : ¬ p true 0 4 := fun t => c12354 h t h5 h4 h3 h2 h1 _x20 _x7 _x29 h0
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c12351 h t h5 h4 h3 h2 h1 _x20 _x7 _x29 h0)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 0 3 := fun t => c153 h t h1 h9 h3 h8 h5
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p false 2 4 := fun t => c112 h h7 h11 h12 h2 _x14 t
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c12360 h t _x14 _x1 _x20 _x7 _x29 _x27
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c602 h h0 h7 h16 h2 h12 t
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p false 0 2 := fun t => c12363 h t h15 _x14 h6 h7 h5 h3 h2 h1 h8 h9 h12 _x27
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c173 h h20 h1 t h5 h18 h3
  have h22 : ¬ p true 1 6 := fun t => c185 h h20 h1 t h18 h5 h14
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : ¬ p false 2 3 := fun t => c132 h h4 h7 h23 h12 t _x14
  have h25 : ¬ p false 5 6 := fun t => c550 h h0 h11 h12 h23 h16 t
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c21 h h25 t)
  have h28 : ¬ p true 1 5 := fun t => c297 h h20 h1 t h27 h18 h26
  have h29 : ¬ p true 0 5 := fun t => c12327 h t h27 h7 h4 h3 h2 h1 h8 h9 h12 h0
  exact c887 h h10 h6 h29 _x27 _x29 h21 h28 h22
theorem c12365 (_x12 : p false 2 3) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x2 : p false 0 2) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 4 := fun t => c136 h _x5 _x4 t _x12 h1 _x10
  have h3 : ¬ p false 1 6 := fun t => c328 h _x5 _x2 _x12 h0 t _x10
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h6 : ¬ p true 2 3 := fun t => c743 h h5 _x28 t _x37 _x40 _x42
  have h7 : ¬ p true 0 2 := fun t => c429 h t _x22 h5 _x42 _x40 h4
  have h8 : ¬ p true 3 5 := fun t => c767 h h5 _x28 _x35 t _x37 _x41
  exact c989 h h7 _x25 _x26 _x27 _x29 h6 h8 _x39
theorem c12366 (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c12309 h t _x1 _x20 _x7 _x29 _x27)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 2 6 := fun t => c342 h h1 _x2 t h3 h0 h2
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c12336 h t _x1 _x20 _x7 _x29 _x27)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c12351 h t h8 h1 h7 h2 h6 _x20 _x7 _x29 h5)
  have h10 : ¬ p false 4 5 := fun t => c602 h h5 h9 t h2 h0 h3
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : ¬ p true 0 5 := fun t => c391 h t h6 h11 h7 h12 _x40
  have h14 : ¬ p false 2 5 := fun t => c12364 h t _x1 _x20 _x7 _x29 _x27
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c12354 h t h8 h1 h7 h2 h6 _x20 _x7 _x29 h5
  have h17 : ¬ p true 0 3 := fun t => c153 h t h6 h11 h7 h12 h8
  have h18 : ¬ p false 2 3 := fun t => c12365 h t _x42 _x39 _x2 h13 _x40 h15 h16 h9 h8 h1 h2 h6 h12 h11 _x29 _x27
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c743 h t h11 h19 h8 _x40 _x42
  have h21 : ¬ p true 1 5 := fun t => c745 h t h11 h19 h8 h12 _x42
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c887 h h17 h16 h13 _x27 _x29 t h21 h20)
  have h24 : ¬ p false 3 4 := fun t => c600 h h1 h9 t h3 h22 h2
  have h25 : ¬ p true 3 5 := fun t => c787 h h23 h11 h7 _x42 t h8
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c1462 h _x7 h18 h14 h4 t h24 h10 _x20)
  have h27 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h25)
  exact c590 h h5 h9 h26 h2 h27 h3
theorem c12367 (_x39 : ¬ p true 3 6) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c12364 h t _x1 _x20 _x7 _x29 _x27
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c12309 h t _x1 _x20 _x7 _x29 _x27)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c12336 h t _x1 _x20 _x7 _x29 _x27)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c12351 h t h6 h5 h4 h3 h2 _x20 _x7 _x29 h1)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 0 3 := fun t => c153 h t h2 h9 h4 h8 h6
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h14 : ¬ p false 4 5 := fun t => c602 h h1 h7 t h3 h12 h13
  have h15 : ¬ p true 5 6 := fun t => c12366 h t _x39 _x2 _x40 _x1 _x20 _x7 _x29 _x27
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c594 h h1 h7 t h12 h3 h16
  have h18 : ¬ p false 1 4 := fun t => c588 h h5 h7 t h12 h13 h16
  exact c12353 h _x2 h0 h18 h17 h16 h14 h11 h3 _x20 _x7 h12 h1
theorem c12368 (_x2 : p false 0 2) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h4 : ¬ p true 0 5 := fun t => c391 h t h0 h1 h3 h2 _x40
  have h5 : ¬ p false 2 5 := fun t => c12364 h t _x1 _x20 _x7 _x29 _x27
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c12309 h t _x1 _x20 _x7 _x29 _x27)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c12336 h t _x1 _x20 _x7 _x29 _x27)
  have h11 : ¬ p true 0 4 := fun t => c12354 h t h10 h9 h3 h8 h0 _x20 _x7 _x29 h7
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c12351 h t h10 h9 h3 h8 h0 _x20 _x7 _x29 h7)
  have h13 : ¬ p true 0 3 := fun t => c153 h t h0 h1 h3 h2 h10
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c12367 h t _x2 _x40 _x1 _x20 _x7 _x29 _x27)
  have h17 : ¬ p true 1 5 := fun t => c779 h t h1 h3 h16 h10 _x40
  have h18 : ¬ p true 1 6 := fun t => c771 h t h1 h6 _x40 h10 h16
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c887 h h13 h11 h4 _x27 _x29 t h17 h18)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : ¬ p true 3 5 := fun t => c781 h h19 h1 h3 h16 t _x40
  have h22 : ¬ p true 5 6 := fun t => c775 h h19 h1 h6 t h16 h10
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h21)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : ¬ p false 3 4 := fun t => c598 h h7 h12 t h23 h8 h20
  have h26 : ¬ p false 4 5 := fun t => c604 h h7 h12 t h23 h15 h20
  have h27 : ¬ p false 1 4 := fun t => c586 h h7 h12 t h15 h23 h24
  exact c12353 h _x2 h5 h27 h25 h24 h26 h14 h8 _x20 _x7 h15 h7
theorem c12369 (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c12364 h t _x1 _x20 _x7 _x29 _x27
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c12309 h t _x1 _x20 _x7 _x29 _x27)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c12336 h t _x1 _x20 _x7 _x29 _x27)
  have h8 : ¬ p true 0 4 := fun t => c12354 h t h7 h6 h5 h4 h3 _x20 _x7 _x29 h2
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c12351 h t h7 h6 h5 h4 h3 _x20 _x7 _x29 h2)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 0 3 := fun t => c153 h t h3 h11 h5 h10 h7
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p true 0 5 := fun t => c391 h t h3 h11 h5 h10 _x40
  have h15 : ¬ p false 0 2 := fun t => c12368 h t _x40 _x1 _x20 _x7 _x29 _x27
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c413 h h16 h3 t _x40 h10 h5
  have h18 : ¬ p true 1 6 := fun t => c425 h h16 h3 t h10 _x40 h1
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c887 h h12 h8 h14 _x27 _x29 t h17 h18)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : ¬ p true 3 6 := fun t => c173 h h16 h3 h19 h7 t h5
  have h22 : ¬ p true 3 5 := fun t => c53 h h16 h3 h19 h7 t h1
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h25 : ¬ p false 4 5 := fun t => c602 h h2 h9 t h4 h13 h23
  have h26 : ¬ p false 3 4 := fun t => c600 h h6 h9 t h23 h20 h4
  have h27 : ¬ p false 1 4 := fun t => c590 h h2 h9 t h4 h24 h23
  have h28 : p false 2 6 := Classical.byContradiction (fun t => c1472 h h15 _x7 h0 t h27 h26 h25 _x20)
  have h29 : p false 2 3 := Classical.byContradiction (fun t => c1482 h h15 _x7 t h0 h27 h26 h25 _x20)
  exact c372 h h2 h6 h4 h13 h29 h28
theorem c12370 (_x42 : p true 5 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t _x8 _x10 _x19
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 2 4 := fun t => c96 h _x3 _x2 t _x19 _x10 _x8
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p false 3 6 := fun t => c602 h _x6 _x4 _x19 _x10 _x8 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 1 4 := fun t => c775 h t h8 h6 _x42 h5 _x37
  have h10 : ¬ p true 3 5 := fun t => c2988 h _x42 h3 h1 h7 _x36 h5 t _x37 h6
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c12288 h t h2 h11 _x4 _x37 h0 _x14 _x10 _x20 _x7 _x8 _x6)
  exact c574 h _x6 _x3 h12 _x19 h11 h13
theorem c12371 (_x2 : p false 0 2) (_x40 : ¬ p true 4 5) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 3 6 := fun t => c602 h h0 _x4 h1 _x10 _x8 t
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 3 := fun t => c153 h t _x22 h6 _x36 h5 _x37
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c96 h h8 _x2 t h1 _x10 _x8
  have h10 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t _x8 _x10 h1
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : ¬ p true 5 6 := fun t => c12370 h t _x2 h1 _x14 _x4 h8 _x37 _x36 _x10 _x20 _x7 _x8 h0
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c560 h _x4 h8 _x8 t h14 h1
  have h16 : ¬ p false 1 4 := fun t => c550 h h0 h8 _x8 t h1 h14
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : ¬ p true 0 2 := fun t => c185 h t _x22 h17 h3 _x37 h11
  have h20 : ¬ p true 3 5 := fun t => c831 h h17 h18 h11 h4 t h3
  have h21 : ¬ p true 1 5 := fun t => c851 h h17 t h4 h12 _x37 h5
  exact c1088 h h19 h7 _x25 _x27 h21 h20 _x40 h13
theorem c12372 (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c417 h _x23 _x22 t _x42 _x41 _x34
  have h1 : ¬ p true 1 6 := fun t => c185 h _x23 _x22 t _x39 _x37 _x34
  exact c887 h _x24 _x25 _x26 _x27 _x29 _x30 h0 h1
theorem c12373 (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c12211 h t _x1 _x20 _x7 _x29 _x27)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c12292 h t _x1 _x20 _x7 _x29 _x27)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c12309 h t _x1 _x20 _x7 _x29 _x27)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c12336 h t _x1 _x20 _x7 _x29 _x27)
  have h9 : ¬ p true 0 3 := fun t => c153 h t h4 h1 h6 h0 h8
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c12351 h t h8 h7 h6 h5 h4 _x20 _x7 _x29 h3)
  have h12 : ¬ p true 0 4 := fun t => c12354 h t h8 h7 h6 h5 h4 _x20 _x7 _x29 h3
  have h13 : ¬ p false 2 5 := fun t => c12364 h t _x1 _x20 _x7 _x29 _x27
  have h14 : ¬ p true 4 5 := fun t => c12369 h t _x1 _x20 _x7 _x29 _x27
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c602 h h3 h11 h15 h5 h2 t
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p false 0 2 := fun t => c12371 h t h14 h13 h12 h11 h8 h6 h5 h4 _x20 _x7 h2 _x27
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h20 : ¬ p true 1 4 := fun t => c173 h h19 h4 t h8 h17 h6
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c550 h h3 h10 h2 h21 h15 t
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h24 : ¬ p true 0 5 := fun t => c12327 h t h23 h11 h7 h6 h5 h4 h0 h1 h2 h3
  have h25 : ¬ p true 2 4 := fun t => c12372 h t h24 h23 h20 h19 h17 h12 h9 h8 h4 h0 _x29 _x27
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  have h27 : ¬ p false 2 3 := fun t => c136 h h7 h11 h26 t h2 h5
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h27 t)
  have h29 : ¬ p true 1 6 := fun t => c189 h h19 h4 t h0 h8 h28
  have h30 : ¬ p true 1 5 := fun t => c297 h h19 h4 t h23 h17 h28
  exact c887 h h9 h12 h24 _x27 _x29 h20 h30 h29
theorem c12375 (_x2 : p false 0 2) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c282 h t _x1 _x8 _x18 _x15 _x14
  have h1 : ¬ p false 5 6 := fun t => c284 h _x2 _x1 _x8 _x18 t _x14
  have h2 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t _x16 _x18 _x15
  exact c1779 h _x4 h2 _x13 _x20 h0 _x10 _x17 h1
theorem c12376 (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 _x16 t _x15
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 _x8 t _x14 _x15
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c127 h h0 t h7 h3 h5 h2
  have h9 : ¬ p true 3 6 := fun t => c763 h h3 h5 h2 h4 t h7
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : ¬ p false 4 5 := fun t => c686 h _x6 h10 _x16 t _x14 _x15
  have h13 : ¬ p false 0 5 := fun t => c282 h t _x1 _x8 h11 _x15 _x14
  have h14 : ¬ p false 0 2 := fun t => c12375 h t h11 h6 _x14 _x4 h1 _x15 _x16 _x10 _x1 _x20 _x8
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c1536 h h14 _x7 t h1 h13 _x10 h6 h12)
  have h17 : ¬ p true 5 6 := fun t => c437 h h0 h15 h5 h3 t h4
  have h18 : ¬ p false 5 6 := fun t => c274 h _x6 _x1 _x8 h16 _x14 t
  exact c21 h h18 h17
end A5.SevenCert
