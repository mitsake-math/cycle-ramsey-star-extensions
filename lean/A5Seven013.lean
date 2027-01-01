import A5Seven012
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c3125 (_x13 : ¬ p false 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c3123 h t _x41 _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c3108 h t _x41 _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : ¬ p true 3 5 := fun t => c3124 h t h6 _x36 h1 h3 _x41 _x35 h5 _x5 _x3
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 2 5 := fun t => c266 h _x6 _x1 _x7 t h8 h1
  have h10 : ¬ p false 2 6 := fun t => c270 h _x5 _x1 _x7 t h1 h8
  have h11 : ¬ p false 1 6 := fun t => c318 h _x5 _x2 _x7 t h1 h8
  have h12 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 _x7 t h3 h8
  have h13 : ¬ p false 1 5 := fun t => c314 h _x6 _x2 _x7 t h8 h1
  have h14 : ¬ p false 2 3 := fun t => c24 h _x4 _x1 _x7 t h8 h3
  exact c1162 h h4 h12 h13 h11 h14 _x13 h9 h10
theorem c3126 (_x13 : p false 2 4) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c246 h _x4 _x3 _x18 t _x7 _x13
  have h1 : ¬ p false 3 4 := fun t => c146 h _x6 _x1 _x7 _x13 t _x18
  have h2 : ¬ p false 4 6 := fun t => c148 h _x3 _x1 _x7 _x13 t _x18
  have h3 : ¬ p false 2 3 := fun t => c738 h _x6 _x5 _x19 _x13 t _x18
  have h4 : ¬ p false 5 6 := fun t => c382 h _x6 _x1 _x7 _x13 _x19 t
  have h5 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 _x13 _x19 t
  have h6 : ¬ p false 2 6 := fun t => c698 h _x5 _x3 _x18 t _x13 _x19
  exact c1712 h _x8 h3 h1 h5 h0 h6 h2 h4
theorem c3127 (_x41 : p true 4 6) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : ¬ p true 4 5 := fun t => c3108 h t _x41 _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c3123 h t _x41 _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c3126 h t h4 h2 h0 _x7 _x6 _x5 _x4 _x3 _x1
  have h6 : ¬ p true 2 6 := fun t => c3125 h h5 t _x41 _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c368 h _x5 _x3 h4 h7 _x7 t
  have h9 : ¬ p false 1 4 := fun t => c498 h _x6 _x5 h2 t _x7 h7
  have h10 : ¬ p false 3 5 := fun t => c270 h _x5 _x1 _x7 h7 h4 t
  have h11 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 h7 h4 t
  have h12 : ¬ p false 2 5 := fun t => c700 h _x4 _x3 h4 h7 t h2
  have h13 : ¬ p false 4 6 := fun t => c390 h _x5 _x1 _x7 h7 t h2
  have h14 : ¬ p false 5 6 := fun t => c392 h _x4 _x1 _x7 h7 t h2
  exact c1762 h h9 h5 h11 h13 h8 h12 h10 h14
theorem c3128 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c821 h t _x29 _x39 _x36 _x35 _x40
  have h1 : ¬ p true 1 5 := fun t => c819 h t _x29 _x39 _x36 _x34 _x40
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h4 : ¬ p false 5 6 := fun t => c432 h _x5 _x2 _x7 h2 _x20 t
  have h5 : ¬ p false 2 3 := fun t => c234 h _x6 _x3 t _x7 h2 _x20
  have h6 : ¬ p false 3 5 := fun t => c570 h _x6 _x3 t h3 h2 _x20
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h10 : ¬ p true 1 6 := fun t => c791 h t _x29 h8 _x34 _x40 h7
  have h11 : ¬ p true 3 4 := fun t => c2973 h _x34 h7 h8 _x35 _x36 _x40 _x39 h9 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  exact c200 h _x3 _x2 _x7 h12 _x20 h13
theorem c3129 (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c345 h _x24 t _x36 _x42 _x31 _x29
  have h1 : ¬ p true 0 5 := fun t => c353 h t _x24 _x29 _x32 _x36 _x35
  exact c1048 h _x22 h0 h1 _x27 _x30 _x37 _x40 _x41
theorem c3130 (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3129 h t _x27 _x22 _x30 _x42 _x37 _x32 _x31 _x40 _x36 _x41 _x35 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1053 h _x22 t h0 _x27 _x30 _x37 _x40 _x41)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c1043 h _x22 h0 t _x27 _x30 _x37 _x40 _x41)
  exact c325 h h2 h1 _x33 _x29 _x32 _x42
theorem c3131 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3130 h t _x22 _x30 _x42 _x33 _x37 _x32 _x31 _x40 _x36 _x41 _x35 _x29)
  have h1 : ¬ p true 0 2 := fun t => c323 h h0 t _x33 _x29 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c373 h h0 t _x31 _x29 _x33 _x36
  have h3 : ¬ p true 0 3 := fun t => c359 h h0 t _x33 _x35 _x31 _x32
  exact c1058 h _x22 h1 h3 h2 _x30 _x37 _x40 _x41
theorem c3132 (_x13 : ¬ p false 2 4) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 4 5 := fun t => c3128 h t h2 _x39 _x36 h0 _x35 h1 _x7 _x6 _x5 _x3 _x2
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 2 6 := fun t => c390 h _x5 _x1 _x7 t h0 h4
  have h6 : ¬ p false 1 5 := fun t => c434 h _x6 _x2 _x7 t h4 h0
  have h7 : ¬ p false 1 6 := fun t => c438 h _x5 _x2 _x7 t h0 h4
  have h8 : ¬ p false 2 5 := fun t => c386 h _x6 _x1 _x7 t h4 h0
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h11 : ¬ p true 3 4 := fun t => c853 h h10 h9 _x35 h2 t _x39
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c142 h _x6 _x1 _x7 t h12 h0
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c1162 h _x8 t h6 h7 h13 _x13 h8 h5)
  have h16 : ¬ p false 5 6 := fun t => c432 h _x5 _x2 _x7 h15 h0 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c829 h h9 t h2 h14 _x39 h17
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c3131 h t h18 h1 h17 h14 h11 h10 h9 h3 _x36 _x41 _x35)
  have h20 : ¬ p true 0 2 := fun t => c285 h t h19 h1 _x39 h17 _x35
  have h21 : ¬ p true 0 3 := fun t => c307 h t h19 h10 h17 _x35 h14
  have h22 : ¬ p true 0 5 := fun t => c277 h t h19 h1 h14 _x36 h17
  have h23 : ¬ p true 0 6 := fun t => c275 h t h19 h1 h14 _x35 h17
  exact c1038 h h20 h21 h22 h23 h18 h11 h3 _x41
theorem c3133 (_x11 : p false 1 6) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c234 h _x6 _x3 t _x7 _x9 _x20
  have h1 : ¬ p false 2 5 := fun t => c494 h _x6 _x5 t _x7 _x9 _x20
  have h2 : ¬ p false 1 5 := fun t => c490 h _x6 _x5 t _x7 _x13 _x20
  have h3 : ¬ p false 3 4 := fun t => c244 h _x6 _x3 t _x13 _x7 _x11
  have h4 : ¬ p false 4 5 := fun t => c438 h _x5 _x2 _x7 _x11 _x20 t
  exact c1662 h _x8 h0 h3 _x18 h2 h1 h4 _x21
theorem c3134 (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c345 h _x24 t _x36 _x42 _x31 _x29
  have h1 : ¬ p true 0 5 := fun t => c353 h t _x24 _x29 _x32 _x36 _x35
  exact c1050 h _x22 h0 h1 _x27 _x30 _x34 _x37 _x41
theorem c3135 (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3134 h t _x27 _x22 _x37 _x32 _x34 _x30 _x42 _x31 _x36 _x41 _x35 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1055 h _x22 t h0 _x27 _x30 _x34 _x37 _x41)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c1045 h _x22 h0 t _x27 _x30 _x34 _x37 _x41)
  exact c325 h h2 h1 _x33 _x29 _x32 _x42
theorem c3136 (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3135 h t _x22 _x37 _x32 _x33 _x34 _x30 _x42 _x31 _x36 _x41 _x35 _x29)
  have h1 : ¬ p true 0 2 := fun t => c323 h h0 t _x33 _x29 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c373 h h0 t _x31 _x29 _x33 _x36
  have h3 : ¬ p true 0 3 := fun t => c359 h h0 t _x33 _x35 _x31 _x32
  exact c1060 h _x22 h1 h3 h2 _x30 _x34 _x37 _x41
theorem c3137 (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 1 5 := fun t => c490 h _x6 _x5 t _x7 _x13 h1
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h6 : ¬ p true 1 4 := fun t => c821 h t h5 h4 _x36 _x35 _x40
  have h7 : ¬ p true 2 4 := fun t => c819 h h3 h5 h4 _x36 t _x40
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h9 : ¬ p false 2 3 := fun t => c234 h _x6 _x3 t _x7 h8 h1
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p false 1 6 := fun t => c3133 h t h8 _x21 _x13 _x18 h1 _x8 _x7 _x6 _x5 _x3 _x2
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c807 h h12 h5 t _x40 _x35 _x36
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c3136 h t h13 h5 h12 h10 h7 h6 h0 h3 _x36 _x41 _x35)
  have h15 : ¬ p true 0 2 := fun t => c285 h t h14 h5 h4 h0 _x35
  have h16 : ¬ p true 0 3 := fun t => c307 h t h14 h12 h0 _x35 h10
  have h17 : ¬ p true 0 5 := fun t => c277 h t h14 h5 h10 _x36 h0
  have h18 : ¬ p true 0 6 := fun t => c275 h t h14 h5 h10 _x35 h0
  exact c1040 h h15 h16 h17 h18 h6 h7 h13 _x41
theorem c3138 (_x34 : p true 2 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c825 h t _x29 _x39 _x42 _x35 _x34
  have h1 : ¬ p true 3 4 := fun t => c805 h _x31 _x29 t _x34 _x36 _x42
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3131 h t h0 _x29 _x42 _x33 h1 _x32 _x31 _x40 _x36 _x41 _x35)
  have h3 : ¬ p true 0 2 := fun t => c285 h t h2 _x29 _x39 _x42 _x35
  have h4 : ¬ p true 0 3 := fun t => c307 h t h2 _x32 _x42 _x35 _x33
  have h5 : ¬ p true 0 5 := fun t => c277 h t h2 _x29 _x33 _x36 _x42
  have h6 : ¬ p true 0 6 := fun t => c275 h t h2 _x29 _x33 _x35 _x42
  exact c1038 h h3 h4 h5 h6 h0 h1 _x40 _x41
theorem c3139 (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c345 h _x24 t _x36 _x42 _x31 _x29
  have h1 : ¬ p true 0 5 := fun t => c353 h t _x24 _x29 _x32 _x36 _x35
  exact c1049 h _x22 h0 h1 _x27 _x30 _x34 _x40 _x41
theorem c3140 (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3139 h t _x27 _x22 _x30 _x34 _x32 _x40 _x42 _x31 _x36 _x41 _x35 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1054 h _x22 t h0 _x27 _x30 _x34 _x40 _x41)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c1044 h _x22 h0 t _x27 _x30 _x34 _x40 _x41)
  exact c325 h h2 h1 _x33 _x29 _x32 _x42
theorem c3141 (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3140 h t _x22 _x30 _x34 _x33 _x32 _x40 _x42 _x31 _x36 _x41 _x35 _x29)
  have h1 : ¬ p true 0 2 := fun t => c323 h h0 t _x33 _x29 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c373 h h0 t _x31 _x29 _x33 _x36
  have h3 : ¬ p true 0 3 := fun t => c359 h h0 t _x33 _x35 _x31 _x32
  exact c1059 h _x22 h1 h3 h2 _x30 _x34 _x40 _x41
theorem c3142 (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c3138 h t _x33 _x32 _x40 _x42 _x31 _x39 _x36 _x41 _x35 _x29
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c3141 h t _x30 _x29 h0 _x33 _x32 _x40 _x42 _x31 _x36 _x41 _x35)
  have h2 : ¬ p true 0 2 := fun t => c285 h t h1 _x29 _x39 _x42 _x35
  have h3 : ¬ p true 0 3 := fun t => c307 h t h1 _x32 _x42 _x35 _x33
  have h4 : ¬ p true 0 5 := fun t => c277 h t h1 _x29 _x33 _x36 _x42
  have h5 : ¬ p true 0 6 := fun t => c275 h t h1 _x29 _x33 _x35 _x42
  exact c1039 h h2 h3 h4 h5 _x30 h0 _x40 _x41
theorem c3143 (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c345 h _x24 t _x36 _x42 _x31 _x29
  have h1 : ¬ p true 0 5 := fun t => c353 h t _x24 _x29 _x32 _x36 _x35
  exact c1047 h _x22 h0 h1 _x27 _x34 _x37 _x40 _x41
theorem c3144 (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3143 h t _x27 _x22 _x37 _x34 _x32 _x40 _x42 _x31 _x36 _x41 _x35 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1052 h _x22 t h0 _x27 _x34 _x37 _x40 _x41)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c1042 h _x22 h0 t _x27 _x34 _x37 _x40 _x41)
  exact c325 h h2 h1 _x33 _x29 _x32 _x42
theorem c3145 (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3144 h t _x22 _x37 _x34 _x33 _x32 _x40 _x42 _x31 _x36 _x41 _x35 _x29)
  have h1 : ¬ p true 0 2 := fun t => c323 h h0 t _x33 _x29 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c373 h h0 t _x31 _x29 _x33 _x36
  have h3 : ¬ p true 0 3 := fun t => c359 h h0 t _x33 _x35 _x31 _x32
  exact c1057 h _x22 h1 h3 h2 _x34 _x37 _x40 _x41
theorem c3146 (_x33 : p true 2 3) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c3138 h t _x33 _x32 _x40 _x42 _x31 _x39 _x36 _x41 _x35 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c3142 h t _x33 _x32 _x40 _x42 _x31 _x39 _x36 _x41 _x35 _x29)
  have h2 : ¬ p true 3 4 := fun t => c839 h _x32 h1 t _x38 _x35 _x36
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c3145 h t h2 _x29 h0 _x33 _x32 _x40 _x42 _x31 _x36 _x41 _x35)
  have h4 : ¬ p true 0 2 := fun t => c285 h t h3 _x29 _x39 _x42 _x35
  have h5 : ¬ p true 0 3 := fun t => c307 h t h3 _x32 _x42 _x35 _x33
  have h6 : ¬ p true 0 5 := fun t => c277 h t h3 _x29 _x33 _x36 _x42
  have h7 : ¬ p true 0 6 := fun t => c275 h t h3 _x29 _x33 _x35 _x42
  exact c1037 h h4 h5 h6 h7 h0 h2 _x40 _x41
theorem c3147 (_x18 : ¬ p false 3 6) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c3132 h t h2 _x36 _x41 _x35 _x8 _x7 _x6 _x5 _x3 _x2 _x1)
  have h4 : ¬ p false 1 5 := fun t => c490 h _x6 _x5 t _x7 h3 h0
  have h5 : ¬ p false 5 6 := fun t => c384 h _x5 _x1 _x7 h3 h0 t
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h8 : ¬ p true 4 5 := fun t => c3137 h t h5 h3 _x18 _x36 _x41 _x35 _x8 _x7 _x6 _x5 _x3 _x2
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c438 h _x5 _x2 _x7 t h0 h9
  have h11 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h3 h9 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : ¬ p true 2 3 := fun t => c3146 h t h13 h12 h8 h7 h6 h2 _x36 _x41 _x35 h1
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c234 h _x6 _x3 h15 _x7 t h0
  have h17 : ¬ p false 3 4 := fun t => c22 h _x5 _x1 _x7 h15 t h9
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  exact c839 h h12 h18 h19 h13 _x35 _x36
theorem c3148 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c113 h t _x24 _x29 _x31 _x35 _x34
  have h1 : ¬ p true 0 2 := fun t => c93 h _x24 t _x34 _x30 _x31 _x38
  have h2 : ¬ p true 0 5 := fun t => c111 h t _x24 _x29 _x30 _x34 _x35
  exact c1148 h _x22 h1 h0 h2 _x32 _x39 _x41 _x42
theorem c3149 (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1143 h _x22 _x24 t _x26 _x32 _x39 _x41 _x42)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1153 h _x22 t _x24 _x26 _x32 _x39 _x41 _x42)
  exact c99 h h0 h1 _x35 _x31 _x29 _x37
theorem c3150 (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3148 h t _x22 _x32 _x38 _x31 _x42 _x39 _x34 _x30 _x41 _x35 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c3149 h t h0 _x22 _x32 _x37 _x31 _x42 _x39 _x41 _x35 _x29)
  have h2 : ¬ p true 0 4 := fun t => c133 h h1 t _x30 _x29 _x33 _x35
  have h3 : ¬ p true 0 2 := fun t => c83 h h1 t _x33 _x29 _x30 _x40
  exact c1158 h _x22 h3 h0 h2 _x32 _x39 _x41 _x42
theorem c3151 (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3150 h t _x32 _x37 _x38 _x31 _x42 _x40 _x39 _x34 _x30 _x33 _x41 _x35 _x29)
  have h1 : ¬ p true 0 3 := fun t => c55 h t h0 _x30 _x40 _x35 _x33
  have h2 : ¬ p true 0 4 := fun t => c63 h t h0 _x31 _x38 _x33 _x34
  have h3 : ¬ p true 0 5 := fun t => c39 h t h0 _x29 _x37 _x34 _x35
  have h4 : ¬ p true 0 2 := fun t => c57 h t h0 _x30 _x40 _x38 _x33
  exact c1138 h h4 h1 h2 h3 _x32 _x39 _x41 _x42
theorem c3152 (_x11 : p false 1 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x18 : p false 3 6) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c801 h _x30 _x29 _x33 _x36 t _x40
  have h1 : ¬ p false 3 5 := fun t => c318 h _x5 _x2 _x7 _x11 _x18 t
  have h2 : ¬ p false 3 4 := fun t => c198 h _x4 _x2 _x7 _x11 _x18 t
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h5 : ¬ p true 1 6 := fun t => c815 h t _x29 h3 _x40 _x34 _x36
  exact c3151 h h5 h4 _x29 h3 _x31 h0 _x40 _x39 _x34 _x30 _x33 _x41 _x35
theorem c3153 (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x18 : p false 3 6) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : ¬ p false 2 4 := fun t => c148 h _x3 _x1 _x7 t h0 _x18
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 _x7 t h0 _x18
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t _x18 h0
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h8 : ¬ p true 5 6 := fun t => c801 h h4 h7 h6 _x36 t _x40
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c316 h _x3 _x2 _x7 t h9 _x18
  have h11 : ¬ p false 2 5 := fun t => c268 h _x3 _x1 _x7 t h9 _x18
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : ¬ p false 1 6 := fun t => c3152 h t h12 _x40 _x39 h2 h4 h6 _x18 _x36 _x41 _x35 h7 _x7 _x5 _x4 _x2
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c1162 h _x8 h3 h10 h13 h5 h1 h11 t)
  have h16 : ¬ p true 3 4 := fun t => c807 h h14 h7 t _x40 _x35 _x36
  have h17 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 h15 _x18 t
  exact c16 h h17 h16
theorem c3154 (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c3127 h t _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c3147 h t _x36 h0 _x35 h2 _x7 _x6 _x5 _x3 _x2 _x1)
  have h4 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t h3 h1
  have h5 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 _x7 t h1 h3
  have h6 : ¬ p false 2 4 := fun t => c148 h _x3 _x1 _x7 t h1 h3
  have h7 : ¬ p true 3 6 := fun t => c3132 h h6 t _x36 h0 _x35 h2 _x7 _x6 _x5 _x3 _x2 _x1
  have h8 : ¬ p true 4 5 := fun t => c3153 h t h7 h3 _x36 h0 _x35 h2 _x7 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c390 h _x5 _x1 _x7 t h1 h9
  have h11 : ¬ p false 1 5 := fun t => c434 h _x6 _x2 _x7 t h9 h1
  have h12 : ¬ p false 1 6 := fun t => c438 h _x5 _x2 _x7 t h1 h9
  have h13 : ¬ p false 2 5 := fun t => c386 h _x6 _x1 _x7 t h9 h1
  exact c1162 h h2 h5 h11 h12 h4 h6 h13 h10
theorem c3155 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c113 h t _x24 _x29 _x31 _x35 _x34
  have h1 : ¬ p true 0 2 := fun t => c93 h _x24 t _x34 _x30 _x31 _x38
  have h2 : ¬ p true 0 5 := fun t => c111 h t _x24 _x29 _x30 _x34 _x35
  exact c1149 h _x22 h1 h0 h2 _x32 _x36 _x41 _x42
theorem c3156 (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1154 h _x22 t _x24 _x26 _x32 _x36 _x41 _x42)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1144 h _x22 _x24 t _x26 _x32 _x36 _x41 _x42)
  exact c85 h h1 h0 _x33 _x29 _x31 _x40
theorem c3157 (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3155 h t _x22 _x42 _x38 _x30 _x32 _x34 _x31 _x36 _x41 _x35 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c3156 h t h0 _x22 _x42 _x33 _x32 _x31 _x40 _x36 _x41 _x29)
  have h2 : ¬ p true 0 4 := fun t => c133 h h1 t _x30 _x29 _x33 _x35
  have h3 : ¬ p true 0 2 := fun t => c83 h h1 t _x33 _x29 _x30 _x40
  exact c1159 h _x22 h3 h0 h2 _x32 _x36 _x41 _x42
theorem c3158 (_x34 : p true 2 4) (_x18 : ¬ p false 3 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 3 4 := fun t => c152 h _x3 _x1 _x7 h2 h1 t
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p false 1 5 := fun t => c488 h _x5 _x4 h1 h2 _x7 t
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p false 4 5 := fun t => c390 h _x5 _x1 _x7 h2 h1 t
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h10 : ¬ p true 1 6 := fun t => c853 h t h6 _x35 _x34 h4 h0
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c486 h _x5 _x4 h1 h11 _x7 t
  have h13 : ¬ p false 2 3 := fun t => c236 h _x4 _x3 t _x7 h11 h1
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c1662 h _x8 h13 h3 _x18 h5 h12 h7 t)
  have h16 : ¬ p false 1 4 := fun t => c432 h _x5 _x2 _x7 t h1 h15
  have h17 : ¬ p false 3 5 := fun t => c272 h _x3 _x1 _x7 h2 h15 t
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : ¬ p true 5 6 := fun t => c825 h h18 h9 h0 t _x35 _x34
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c3157 h t h20 h19 h18 h14 h10 _x34 h6 h8 _x36 _x41 _x35 h9)
  have h22 : ¬ p true 0 3 := fun t => c55 h t h21 h18 h8 _x35 h14
  have h23 : ¬ p true 0 4 := fun t => c63 h t h21 h6 h19 h14 _x34
  have h24 : ¬ p true 0 5 := fun t => c39 h t h21 h9 h4 _x34 _x35
  have h25 : ¬ p true 0 2 := fun t => c57 h t h21 h18 h8 h19 h14
  exact c1139 h h25 h22 h23 h24 h10 _x36 _x41 h20
theorem c3159 (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c494 h _x6 _x5 t _x7 _x9 _x20
  have h1 : ¬ p false 2 3 := fun t => c234 h _x6 _x3 t _x7 _x9 _x20
  exact c1662 h _x8 h1 _x16 _x18 _x10 h0 _x19 _x21
theorem c3160 (_x12 : ¬ p false 2 3) (_x30 : p true 1 4) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c1662 h _x8 _x12 _x16 _x18 _x10 t _x19 _x21)
  have h4 : ¬ p true 1 6 := fun t => c843 h t _x30 h1 _x35 h2 h0
  have h5 : ¬ p false 1 6 := fun t => c486 h _x5 _x4 _x20 t _x7 h3
  exact c11 h h5 h4
theorem c3161 (_x24 : p true 0 3) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) : False := by
  have h0 : ¬ p true 0 6 := fun t => c567 h t _x24 _x37 _x40 _x31 _x32
  have h1 : ¬ p true 0 4 := fun t => c581 h t _x24 _x39 _x32 _x31 _x40
  have h2 : ¬ p true 0 5 := fun t => c579 h t _x24 _x39 _x32 _x30 _x40
  exact c2306 h h2 h1 _x32 _x28 _x34 h0 _x30 _x36 _x37 _x39 _x40 _x42
theorem c3162 (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c960 h _x22 _x24 t _x26 _x28 _x33 _x34 _x36)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c950 h _x22 _x24 _x26 t _x28 _x33 _x34 _x36)
  exact c603 h h1 h0 _x40 _x31 _x29 _x39
theorem c3163 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3162 h t _x22 _x24 _x33 _x28 _x34 _x39 _x31 _x40 _x36 _x29)
  have h1 : ¬ p true 0 6 := fun t => c619 h t h0 _x40 _x30 _x29 _x39
  have h2 : ¬ p true 0 4 := fun t => c601 h h0 t _x37 _x39 _x32 _x31
  exact c955 h _x22 _x24 h2 h1 _x28 _x33 _x34 _x36
theorem c3164 (_x18 : ¬ p false 3 6) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c3127 h t _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p true 2 6 := fun t => c3154 h t _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p false 3 4 := fun t => c152 h _x3 _x1 _x7 h3 h1 t
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 1 5 := fun t => c488 h _x5 _x4 h1 h3 _x7 t
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p false 4 5 := fun t => c390 h _x5 _x1 _x7 h3 h1 t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h13 : ¬ p true 2 4 := fun t => c3158 h t _x18 h2 h0 _x35 h10 _x7 _x5 _x4 _x3 _x2 _x1
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c384 h _x5 _x1 _x7 h14 h1 t
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p false 1 4 := fun t => c3159 h t h15 _x18 h4 h6 h8 h1 h10 _x7 _x6 _x5 _x3
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c775 h h18 t _x35 h16 h12 h5
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c3160 h t h18 h15 _x18 h4 h6 h8 h1 _x35 h10 _x7 _x5 _x4)
  have h21 : ¬ p false 1 6 := fun t => c186 h _x3 _x1 t h1 h14 h20
  have h22 : ¬ p false 3 5 := fun t => c734 h _x6 _x5 t h20 h14 h1
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c17 h h22 t)
  have h25 : ¬ p true 2 3 := fun t => c843 h h23 h18 h9 _x35 t h12
  have h26 : ¬ p true 0 3 := fun t => c3161 h t h23 h19 h18 h16 h13 h12 h5 h7 h9 h2
  have h27 : p true 0 1 := Classical.byContradiction (fun t => c3163 h t h26 h25 h23 h19 h18 h13 h12 h5 h7 h9 h2 h11)
  have h28 : ¬ p true 0 4 := fun t => c547 h t h27 h23 h16 h24 h5
  have h29 : ¬ p true 0 6 := fun t => c531 h t h27 h7 h9 h5 h12
  have h30 : ¬ p true 0 5 := fun t => c539 h t h27 h23 h12 h5 h9
  exact c2306 h h30 h28 h23 h19 h13 h29 h18 h2 h5 h12 h9 h16
theorem c3165 (_x39 : p true 3 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c859 h t _x31 _x40 _x34 _x33 _x39
  have h1 : ¬ p true 5 6 := fun t => c829 h _x31 _x30 _x34 _x33 _x39 t
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3157 h t h1 _x38 _x30 _x33 h0 _x34 _x31 _x40 _x36 _x41 _x35 _x29)
  have h3 : ¬ p true 0 3 := fun t => c55 h t h2 _x30 _x40 _x35 _x33
  have h4 : ¬ p true 0 4 := fun t => c63 h t h2 _x31 _x38 _x33 _x34
  have h5 : ¬ p true 0 5 := fun t => c39 h t h2 _x29 _x37 _x34 _x35
  have h6 : ¬ p true 0 2 := fun t => c57 h t h2 _x30 _x40 _x38 _x33
  exact c1139 h h6 h3 h4 h5 h0 _x36 _x41 h1
theorem c3166 (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c113 h t _x24 _x29 _x31 _x35 _x34
  have h1 : ¬ p true 0 1 := fun t => c67 h _x24 t _x31 _x40 _x34 _x33
  have h2 : ¬ p true 0 2 := fun t => c93 h _x24 t _x34 _x30 _x31 _x38
  have h3 : ¬ p true 0 5 := fun t => c111 h t _x24 _x29 _x30 _x34 _x35
  exact c1151 h h1 h2 h0 h3 _x32 _x36 _x39 _x41
theorem c3167 (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1146 h _x22 _x24 t _x26 _x32 _x36 _x39 _x41)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1156 h _x22 t _x24 _x26 _x32 _x36 _x39 _x41)
  exact c99 h h0 h1 _x35 _x31 _x29 _x37
theorem c3168 (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c3165 h t _x38 _x34 _x30 _x33 _x37 _x31 _x40 _x36 _x41 _x35 _x29
  have h1 : ¬ p true 0 3 := fun t => c3166 h t _x32 h0 _x38 _x34 _x30 _x33 _x31 _x40 _x36 _x41 _x35 _x29
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3167 h t _x26 h1 _x32 h0 _x37 _x31 _x36 _x41 _x35 _x29)
  have h3 : ¬ p true 0 4 := fun t => c63 h t h2 _x31 _x38 _x33 _x34
  have h4 : ¬ p true 0 2 := fun t => c57 h t h2 _x30 _x40 _x38 _x33
  exact c1141 h h4 h1 h3 _x26 _x32 _x36 h0 _x41
theorem c3169 (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c3165 h t _x38 _x34 _x30 _x33 _x37 _x31 _x40 _x36 _x41 _x35 _x29
  have h1 : ¬ p true 0 3 := fun t => c3166 h t _x32 h0 _x38 _x34 _x30 _x33 _x31 _x40 _x36 _x41 _x35 _x29
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c3168 h t _x32 _x38 _x34 _x30 _x33 _x37 _x31 _x40 _x36 _x41 _x35 _x29)
  have h3 : ¬ p true 0 4 := fun t => c133 h h2 t _x30 _x29 _x33 _x35
  have h4 : ¬ p true 0 1 := fun t => c51 h h2 t _x30 _x37 _x33 _x35
  have h5 : ¬ p true 0 2 := fun t => c83 h h2 t _x33 _x29 _x30 _x40
  exact c1161 h h4 h5 h1 h3 _x32 _x36 h0 _x41
theorem c3170 (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c113 h t _x24 _x29 _x31 _x35 _x34
  have h1 : ¬ p true 0 1 := fun t => c67 h _x24 t _x31 _x40 _x34 _x33
  have h2 : ¬ p true 0 2 := fun t => c93 h _x24 t _x34 _x30 _x31 _x38
  have h3 : ¬ p true 0 5 := fun t => c111 h t _x24 _x29 _x30 _x34 _x35
  exact c1147 h h1 h2 h0 h3 _x36 _x39 _x41 _x42
theorem c3171 (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1152 h _x22 t _x24 _x26 _x36 _x39 _x41 _x42)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1142 h _x22 _x24 t _x26 _x36 _x39 _x41 _x42)
  exact c85 h h1 h0 _x33 _x29 _x31 _x40
theorem c3172 (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3171 h t _x26 _x24 _x42 _x39 _x33 _x31 _x40 _x36 _x41 _x29)
  have h1 : ¬ p true 0 4 := fun t => c63 h t h0 _x31 _x38 _x33 _x34
  have h2 : ¬ p true 0 2 := fun t => c57 h t h0 _x30 _x40 _x38 _x33
  exact c1137 h h2 _x24 h1 _x26 _x36 _x39 _x41 _x42
theorem c3173 (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c3165 h t _x38 _x34 _x30 _x33 _x37 _x31 _x40 _x36 _x41 _x35 _x29
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c3169 h t _x38 _x34 _x30 _x33 _x37 _x31 _x40 _x36 _x41 _x35 _x29)
  have h2 : ¬ p true 5 6 := fun t => c835 h h1 _x30 _x37 _x33 _x35 t
  have h3 : ¬ p true 0 3 := fun t => c3170 h t h2 h0 _x38 _x34 _x30 _x33 _x31 _x40 _x36 _x41 _x35 _x29
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c3172 h t h3 h2 h0 _x38 _x34 _x30 _x33 _x31 _x40 _x36 _x41 _x29)
  have h5 : ¬ p true 0 4 := fun t => c133 h h4 t _x30 _x29 _x33 _x35
  have h6 : ¬ p true 0 1 := fun t => c51 h h4 t _x30 _x37 _x33 _x35
  have h7 : ¬ p true 0 2 := fun t => c83 h h4 t _x33 _x29 _x30 _x40
  exact c1157 h h6 h7 h3 h5 _x36 h0 _x41 h2
theorem c3174 (_x35 : p true 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p true 4 6 := fun t => c3127 h t _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p true 2 6 := fun t => c3154 h t _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c390 h _x5 _x1 _x7 h5 h3 t
  have h7 : ¬ p false 1 5 := fun t => c488 h _x5 _x4 h3 h5 _x7 t
  have h8 : ¬ p false 3 4 := fun t => c152 h _x3 _x1 _x7 h5 h3 t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c3164 h t _x35 _x7 _x6 _x5 _x4 _x3 _x2 _x1)
  have h13 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t h12 h3
  have h14 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 _x7 t h3 h12
  have h15 : ¬ p false 2 4 := fun t => c148 h _x3 _x1 _x7 t h3 h12
  have h16 : ¬ p false 3 5 := fun t => c270 h _x5 _x1 _x7 h5 h12 t
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  exact c3173 h h20 h19 h1 h18 h17 h11 h10 h9 h4 h2 _x35
theorem c3175 (_x9 : p false 1 4) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 _x14
  have h1 : ¬ p false 3 5 := fun t => c128 h _x4 _x3 t _x14 _x7 _x9
  have h2 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 _x7 _x14 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h6 : ¬ p true 1 6 := fun t => c815 h t _x29 h4 _x40 _x34 _x36
  have h7 : ¬ p true 3 6 := fun t => c2322 h _x34 h3 h4 t _x40 _x41 h5
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  exact c366 h _x5 _x3 h9 h8 _x7 _x14
theorem c3176 (_x11 : p false 1 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x9 : ¬ p false 1 4) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c478 h _x6 _x4 t _x14 _x10 _x11
  have h1 : ¬ p false 4 5 := fun t => c484 h _x6 _x4 t _x14 _x7 _x11
  have h2 : ¬ p false 4 6 := fun t => c486 h _x5 _x4 t _x11 _x7 _x14
  have h3 : ¬ p false 3 5 := fun t => c364 h _x6 _x3 t _x14 _x7 _x11
  have h4 : ¬ p false 2 3 := fun t => c358 h _x6 _x3 t _x14 _x10 _x11
  exact c1612 h _x8 h4 h3 _x18 _x9 h0 h1 h2
theorem c3177 (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h1 : ¬ p true 0 1 := fun t => c187 h _x24 t _x32 _x41 _x34 _x33
  have h2 : ¬ p true 0 6 := fun t => c239 h t _x24 _x33 _x34 _x30 _x32
  have h3 : ¬ p true 0 4 := fun t => c241 h t _x24 _x33 _x36 _x32 _x30
  exact c1100 h h1 h0 h3 h2 _x31 _x35 _x38 _x42
theorem c3178 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1110 h _x22 _x23 _x24 t _x31 _x35 _x38 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1105 h _x22 _x23 _x24 t _x31 _x35 _x38 _x42)
  exact c257 h h1 h0 _x34 _x33 _x29 _x32
theorem c3179 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3178 h t _x22 _x24 _x42 _x33 _x38 _x32 _x31 _x34 _x35 _x29)
  have h1 : ¬ p true 0 6 := fun t => c203 h t h0 _x33 _x29 _x30 _x41
  have h2 : ¬ p true 0 4 := fun t => c209 h t h0 _x33 _x39 _x32 _x30
  exact c1095 h _x22 _x24 h2 h1 _x31 _x35 _x38 _x42
theorem c3180 (_x33 : p true 2 3) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c815 h _x32 _x29 t _x40 _x34 _x36
  have h1 : ¬ p true 1 5 := fun t => c819 h t _x29 _x39 _x36 _x34 _x40
  have h2 : ¬ p true 5 6 := fun t => c801 h _x30 _x29 _x33 _x36 t _x40
  have h3 : ¬ p true 0 3 := fun t => c3177 h t h2 _x33 h0 _x32 h1 _x30 _x34 _x36 _x41 _x35 _x29
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c3179 h t h3 h2 _x33 h0 _x32 h1 _x39 _x30 _x34 _x41 _x35 _x29)
  have h5 : ¬ p true 0 6 := fun t => c167 h t h4 _x30 _x34 _x33 _x39
  have h6 : ¬ p true 0 4 := fun t => c179 h t h4 _x32 _x36 _x33 _x37
  have h7 : ¬ p true 0 2 := fun t => c177 h t h4 _x30 _x41 _x39 _x33
  exact c1090 h h7 h3 h6 h5 h1 _x35 h0 h2
theorem c3181 (_x18 : ¬ p false 3 6) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p false 1 4 := fun t => c3175 h t _x34 _x40 _x36 _x41 h1 h0 _x7 _x6 _x5 _x4 _x3
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 1 5 := fun t => c819 h t h0 h4 _x36 _x34 _x40
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c3176 h t h6 _x18 h2 h1 _x8 _x7 _x6 _x5 _x4 _x3
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c815 h h8 h0 t _x40 _x34 _x36
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 h1 h10 t
  have h12 : ¬ p false 2 4 := fun t => c126 h _x4 _x3 h10 h6 _x7 t
  have h13 : ¬ p false 2 6 := fun t => c362 h _x6 _x3 h10 h6 _x7 t
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h15 : ¬ p true 2 3 := fun t => c3180 h t h14 h8 h4 h3 _x34 _x40 _x36 _x41 _x35 h0
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c262 h _x6 _x1 _x7 h16 h10 t
  have h18 : ¬ p false 4 5 := fun t => c116 h _x4 _x3 h16 _x7 h6 t
  exact c1812 h h2 h12 h11 h18 h7 h13 _x18 h17
theorem c3182 (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c3181 h t _x34 _x40 _x36 _x41 _x35 _x8 _x7 _x6 _x5 _x4 _x3 _x1)
  have h3 : ¬ p false 1 6 := fun t => c366 h _x5 _x3 h2 t _x7 h0
  have h4 : ¬ p false 3 5 := fun t => c266 h _x6 _x1 _x7 h0 t h2
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  exact c815 h h5 h1 h6 _x40 _x34 _x36
theorem c3183 (_x11 : p false 1 6) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 5 6 := fun t => c426 h _x4 _x1 _x11 t _x14 _x13
  have h1 : ¬ p false 3 5 := fun t => c364 h _x6 _x3 t _x14 _x7 _x11
  have h2 : ¬ p false 3 4 := fun t => c244 h _x6 _x3 t _x13 _x7 _x11
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  exact c2332 h h5 h4 h3 _x41 _x40 _x39
theorem c3184 (_x38 : p true 3 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c2095 h t _x36 _x37 _x38 _x39 _x40 _x41 _x42)
  exact c2326 h h0 _x37 _x38 _x39 _x40 _x41 _x42
theorem c3185 (_x9 : p false 1 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 _x14
  have h1 : ¬ p false 3 5 := fun t => c128 h _x4 _x3 t _x14 _x7 _x9
  have h2 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 _x7 _x14 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  exact c3184 h h4 h5 _x41 _x39 _x36 _x40 h3
theorem c3186 (_x10 : p false 1 5) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c474 h _x6 _x4 _x13 _x7 _x10 t
  have h1 : ¬ p false 3 4 := fun t => c124 h _x5 _x3 t _x13 _x7 _x10
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c2332 h h3 _x38 h2 _x41 _x40 _x39
theorem c3187 (_x24 : p true 0 3) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c571 h t _x24 _x38 _x31 _x30 _x41
  have h1 : ¬ p true 0 5 := fun t => c559 h t _x24 _x29 _x32 _x41 _x40
  have h2 : ¬ p true 0 4 := fun t => c581 h t _x24 _x39 _x32 _x31 _x40
  have h3 : ¬ p true 0 1 := fun t => c545 h _x24 t _x32 _x41 _x40 _x38
  exact c946 h h3 h2 h1 h0 _x28 _x33 _x34 _x35
theorem c3188 (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c785 h _x29 t _x36 _x41 _x40 _x38
  have h1 : ¬ p true 0 4 := fun t => c1999 h _x32 _x22 _x31 t _x35 _x36 _x37 _x38 _x39 _x40
  have h2 : ¬ p true 0 6 := fun t => c2054 h _x31 _x22 t _x34 _x32 h0 _x29 h1 _x35 _x36 _x37 _x40 _x41
  exact c956 h _x22 _x24 h1 h2 h0 _x33 _x34 _x35
theorem c3189 (_x37 : p true 3 4) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c785 h _x29 t _x36 _x41 _x40 _x38
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c3188 h t _x37 _x24 _x31 _x33 _x38 _x32 _x39 _x34 _x40 _x36 _x41 _x35 _x29)
  have h2 : ¬ p true 0 6 := fun t => c531 h t h1 _x31 _x40 _x37 _x39
  have h3 : ¬ p true 0 4 := fun t => c529 h t h1 _x31 _x38 _x39 _x41
  have h4 : ¬ p true 0 5 := fun t => c543 h t h1 _x32 _x41 _x37 _x38
  exact c941 h _x24 h3 h4 h2 h0 _x33 _x34 _x35
theorem c3190 (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c956 h _x22 _x24 t _x27 _x28 _x33 _x34 _x35)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c951 h _x22 _x24 t _x27 _x28 _x33 _x34 _x35)
  exact c607 h h1 h0 _x41 _x32 _x29 _x38
theorem c3191 (_x38 : p true 3 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p false 1 4 := fun t => c3185 h t _x39 _x40 _x36 _x41 h0 _x7 _x6 _x5 _x4 _x3
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 1 2 := fun t => c785 h _x29 t _x36 _x41 _x40 _x38
  have h5 : ¬ p true 2 3 := fun t => c845 h _x32 h2 _x40 _x38 t _x36
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c3186 h t _x38 _x39 h3 _x40 _x41 _x7 _x6 _x5 _x4 _x3
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c3187 h t h8 h5 h4 _x38 h2 _x32 _x39 _x34 _x40 _x41 _x35 _x29
  have h10 : ¬ p true 3 4 := fun t => c3189 h t h9 h8 h5 _x38 _x32 _x39 _x34 _x40 _x36 _x41 _x35 _x29
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c714 h _x6 _x4 h11 h6 h0 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 6 := fun t => c2371 h h2 t _x38 _x39 _x40 _x41 h13
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c3190 h t h14 h9 h5 h4 _x38 _x32 _x34 _x41 _x35 _x29)
  have h16 : ¬ p true 0 4 := fun t => c529 h t h15 h8 _x38 _x39 _x41
  have h17 : ¬ p true 0 5 := fun t => c523 h t h15 h2 _x41 _x39 _x38
  exact c941 h h9 h16 h17 h14 h4 h5 _x34 _x35
theorem c3192 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c557 h t _x24 _x29 _x31 _x42 _x41
  exact c2070 h _x24 _x33 _x34 _x30 _x28 _x29 h0 _x35 _x39 _x40 _x41 _x42
theorem c3193 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c2071 h t _x24 _x33 _x34 _x28 _x29 _x25 _x35 _x37 _x40 _x42)
  have h1 : ¬ p true 0 1 := fun t => c517 h h0 t _x30 _x37 _x39 _x42
  have h2 : ¬ p true 0 6 := fun t => c619 h t h0 _x40 _x30 _x29 _x39
  exact c956 h h1 _x24 _x25 h2 _x28 _x33 _x34 _x35
theorem c3194 (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p false 1 6 := fun t => c3183 h t _x39 h0 _x40 _x41 h1 _x7 _x6 _x4 _x3 _x1
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p false 1 4 := fun t => c3185 h t _x39 _x40 _x36 _x41 h1 _x7 _x6 _x5 _x4 _x3
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c3191 h t h3 _x39 _x34 _x40 _x36 _x41 _x35 _x29 _x7 _x6 _x5 _x4 _x3
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 h1 h7 t
  have h9 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 h7 t _x7 h0
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : ¬ p true 2 3 := fun t => c799 h h11 _x29 t _x36 _x41 _x40
  have h13 : ¬ p true 1 2 := fun t => c779 h h11 t _x36 _x39 h10 _x40
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p false 5 6 := fun t => c262 h _x6 _x1 _x7 h14 h7 t
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c3192 h t h16 h13 h12 h11 h5 _x39 _x34 _x40 _x41 _x35 _x29
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c3193 h t h17 h16 h13 h12 h10 h5 _x39 _x34 _x40 _x35 _x29)
  have h19 : ¬ p true 0 6 := fun t => c603 h t h18 _x40 h11 _x29 _x39
  have h20 : ¬ p true 0 1 := fun t => c513 h h18 t _x29 _x39 h16 _x40
  have h21 : ¬ p true 0 5 := fun t => c597 h t h18 h10 _x29 h3 h16
  exact c951 h h20 h17 h21 h19 h13 h12 _x34 _x35
theorem c3195 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 _x7 _x14 t _x18
  have h1 : ¬ p false 3 5 := fun t => c266 h _x6 _x1 _x7 _x14 t _x18
  have h2 : ¬ p false 1 6 := fun t => c366 h _x5 _x3 _x18 t _x7 _x14
  have h3 : ¬ p false 2 6 := fun t => c288 h _x3 _x1 _x10 _x14 t _x18
  have h4 : ¬ p false 2 3 := fun t => c370 h _x6 _x5 _x10 _x7 t _x18
  exact c3115 h _x10 h3 h4 h1 h0 h2 _x13 _x8 _x7 _x6 _x5 _x3
theorem c3196 (_x24 : p true 0 3) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c571 h t _x24 _x38 _x31 _x30 _x41
  have h1 : ¬ p true 0 4 := fun t => c557 h t _x24 _x29 _x31 _x42 _x41
  have h2 : ¬ p true 0 5 := fun t => c559 h t _x24 _x29 _x32 _x41 _x40
  have h3 : ¬ p true 0 1 := fun t => c549 h _x24 t _x32 _x42 _x40 _x37
  exact c946 h h3 h1 h2 h0 _x28 _x33 _x34 _x35
theorem c3197 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c2071 h t _x24 _x33 _x34 _x28 _x29 _x25 _x35 _x37 _x40 _x42)
  have h1 : ¬ p true 0 1 := fun t => c505 h h0 t _x29 _x37 _x41 _x42
  have h2 : ¬ p true 0 6 := fun t => c621 h t h0 _x40 _x37 _x29 _x32
  exact c956 h h1 _x24 _x25 h2 _x28 _x33 _x34 _x35
theorem c3198 (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3196 h t _x30 _x33 _x31 _x28 _x37 _x42 _x38 _x32 _x34 _x40 _x41 _x35 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c3197 h t h0 _x33 _x28 _x37 _x42 _x32 _x34 _x40 _x41 _x35 _x29)
  have h2 : ¬ p true 0 1 := fun t => c547 h h1 t _x32 _x42 _x38 _x37
  have h3 : ¬ p true 0 6 := fun t => c587 h t h1 _x30 _x29 _x38 _x42
  have h4 : ¬ p true 0 5 := fun t => c597 h t h1 _x37 _x29 _x32 _x42
  exact c951 h h2 h0 h4 h3 _x28 _x33 _x34 _x35
theorem c3199 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : ¬ p true 2 4 := fun t => c3182 h t _x40 _x36 _x41 _x35 _x8 _x7 _x6 _x5 _x4 _x3 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c3194 h t h2 _x40 _x36 _x41 _x35 h1 _x7 _x6 _x5 _x4 _x3 _x1
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c366 h _x5 _x3 h5 t _x7 h0
  have h7 : ¬ p false 3 5 := fun t => c266 h _x6 _x1 _x7 h0 t h5
  have h8 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 _x7 h0 t h5
  have h9 : ¬ p false 3 4 := fun t => c146 h _x6 _x1 _x7 h3 t h5
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h14 : ¬ p true 1 2 := fun t => c785 h h1 t _x36 _x41 _x40 h11
  have h15 : ¬ p false 1 5 := fun t => c3195 h t h5 h3 h0 _x8 _x7 _x6 _x5 _x3 _x1
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c799 h h16 h1 t _x36 _x41 _x40
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c250 h _x6 _x4 t _x7 h18 h5
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  exact c3198 h h20 h17 h1 h16 h14 h13 h12 h11 h10 h2 _x40 _x41 _x35
theorem c3200 (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c128 h _x4 _x3 t _x14 _x7 _x9
  have h1 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 _x7 _x14 t
  exact c1712 h _x8 _x12 _x16 h0 _x11 _x15 _x20 h1
theorem c3201 (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h1 : ¬ p true 0 1 := fun t => c187 h _x24 t _x32 _x41 _x34 _x33
  have h2 : ¬ p true 0 6 := fun t => c239 h t _x24 _x33 _x34 _x30 _x32
  have h3 : ¬ p true 0 4 := fun t => c241 h t _x24 _x33 _x36 _x32 _x30
  exact c1099 h h1 h0 h3 h2 _x31 _x35 _x40 _x42
theorem c3202 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1109 h _x22 t _x24 _x25 _x31 _x35 _x40 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1094 h _x22 _x24 _x25 t _x31 _x35 _x40 _x42)
  exact c203 h h1 h0 _x33 _x29 _x30 _x41
theorem c3203 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3202 h t _x25 _x24 _x42 _x31 _x30 _x33 _x40 _x41 _x35 _x29)
  have h1 : ¬ p true 0 6 := fun t => c167 h t h0 _x30 _x34 _x33 _x39
  have h2 : ¬ p true 0 2 := fun t => c177 h t h0 _x30 _x41 _x39 _x33
  exact c1089 h h2 _x24 _x25 h1 _x31 _x35 _x40 _x42
theorem c3204 (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3201 h t _x42 _x31 _x30 _x33 _x34 _x32 _x40 _x36 _x41 _x35 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c3203 h t h0 _x42 _x31 _x30 _x33 _x39 _x34 _x40 _x41 _x35 _x29)
  have h2 : ¬ p true 0 2 := fun t => c219 h h1 t _x36 _x32 _x29 _x37
  have h3 : ¬ p true 0 1 := fun t => c179 h h1 t _x32 _x36 _x33 _x37
  have h4 : ¬ p true 0 6 := fun t => c257 h t h1 _x34 _x33 _x29 _x32
  exact c1104 h h3 h2 h0 h4 _x31 _x35 _x40 _x42
theorem c3205 (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h1 : ¬ p true 0 1 := fun t => c187 h _x24 t _x32 _x41 _x34 _x33
  have h2 : ¬ p true 0 6 := fun t => c239 h t _x24 _x33 _x34 _x30 _x32
  have h3 : ¬ p true 0 4 := fun t => c241 h t _x24 _x33 _x36 _x32 _x30
  exact c1101 h h1 h0 h3 h2 _x31 _x35 _x38 _x40
theorem c3206 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1111 h _x22 t _x24 _x25 _x31 _x35 _x38 _x40)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1096 h _x22 _x24 _x25 t _x31 _x35 _x38 _x40)
  exact c203 h h1 h0 _x33 _x29 _x30 _x41
theorem c3207 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3206 h t _x25 _x24 _x38 _x31 _x30 _x33 _x40 _x41 _x35 _x29)
  have h1 : ¬ p true 0 6 := fun t => c167 h t h0 _x30 _x34 _x33 _x39
  have h2 : ¬ p true 0 2 := fun t => c177 h t h0 _x30 _x41 _x39 _x33
  exact c1091 h h2 _x24 _x25 h1 _x31 _x35 _x38 _x40
theorem c3208 (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c3204 h t _x31 _x30 _x33 _x39 _x34 _x37 _x32 _x40 _x36 _x41 _x35 _x29)
  have h1 : ¬ p true 3 5 := fun t => c817 h _x30 _x29 t h0 _x36 _x34
  have h2 : ¬ p true 0 3 := fun t => c3205 h t h1 _x31 _x30 _x33 _x34 _x32 _x40 _x36 _x41 _x35 _x29
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c3207 h t h2 h1 _x31 _x30 _x33 _x39 _x34 _x40 _x41 _x35 _x29)
  have h4 : ¬ p true 0 2 := fun t => c219 h h3 t _x36 _x32 _x29 _x37
  have h5 : ¬ p true 0 1 := fun t => c179 h h3 t _x32 _x36 _x33 _x37
  have h6 : ¬ p true 0 6 := fun t => c257 h t h3 _x34 _x33 _x29 _x32
  exact c1106 h h5 h4 h2 h6 _x31 _x35 h1 _x40
theorem c3209 (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h1 : ¬ p true 0 1 := fun t => c187 h _x24 t _x32 _x41 _x34 _x33
  have h2 : ¬ p true 0 6 := fun t => c239 h t _x24 _x33 _x34 _x30 _x32
  have h3 : ¬ p true 0 4 := fun t => c241 h t _x24 _x33 _x36 _x32 _x30
  exact c1097 h h1 h0 h3 h2 _x35 _x38 _x40 _x42
theorem c3210 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1092 h _x22 _x24 _x25 t _x35 _x38 _x40 _x42)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1107 h _x22 t _x24 _x25 _x35 _x38 _x40 _x42)
  exact c215 h h0 h1 _x34 _x37 _x29 _x32
theorem c3211 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3210 h t _x25 _x24 _x42 _x38 _x34 _x37 _x32 _x40 _x35 _x29)
  have h1 : ¬ p true 0 6 := fun t => c167 h t h0 _x30 _x34 _x33 _x39
  have h2 : ¬ p true 0 2 := fun t => c177 h t h0 _x30 _x41 _x39 _x33
  exact c1087 h h2 _x24 _x25 h1 _x35 _x38 _x40 _x42
theorem c3212 (_x30 : p true 1 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c3208 h t _x30 _x29 _x33 _x39 _x34 _x37 _x32 _x40 _x36 _x41 _x35)
  have h1 : ¬ p true 3 5 := fun t => c855 h _x32 h0 t _x33 _x34 _x41
  have h2 : ¬ p true 5 6 := fun t => c793 h h0 _x29 _x33 _x34 _x41 t
  have h3 : ¬ p true 0 3 := fun t => c3209 h t h2 h1 _x30 _x33 _x34 _x32 _x40 _x36 _x41 _x35 _x29
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c3211 h t h3 h2 h1 _x30 _x33 _x39 _x34 _x37 _x32 _x40 _x41 _x35 _x29)
  have h5 : ¬ p true 0 2 := fun t => c219 h h4 t _x36 _x32 _x29 _x37
  have h6 : ¬ p true 0 1 := fun t => c179 h h4 t _x32 _x36 _x33 _x37
  have h7 : ¬ p true 0 6 := fun t => c257 h t h4 _x34 _x33 _x29 _x32
  exact c1102 h h6 h5 h3 h7 _x35 h1 _x40 h2
theorem c3213 (_x10 : p false 1 5) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 1 6 := fun t => c484 h _x6 _x4 h2 h1 _x7 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h6 : ¬ p false 2 3 := fun t => c116 h _x4 _x3 t _x7 _x10 h2
  have h7 : ¬ p false 2 6 := fun t => c482 h _x6 _x4 h2 _x10 _x7 t
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : ¬ p false 1 4 := fun t => c3200 h t h7 h6 _x16 h3 _x20 h1 _x8 _x7 _x6 _x4 _x3
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  exact c3212 h h10 h8 h5 _x35 _x39 _x34 h0 h4 _x40 _x36 _x41
theorem c3214 (_x39 : p true 3 6) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 h0 h1 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p false 1 6 := fun t => c484 h _x6 _x4 h1 h0 _x7 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p false 4 6 := fun t => c386 h _x6 _x1 _x7 h0 h1 t
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h8 : ¬ p false 1 5 := fun t => c3213 h t _x39 _x34 h2 h6 _x40 _x36 _x41 _x35 _x8 _x7 _x6 _x4 _x3
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c805 h h9 h7 h3 _x34 _x36 t
  have h11 : ¬ p true 3 5 := fun t => c857 h h5 h9 t h3 _x34 _x36
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : ¬ p false 1 4 := fun t => c430 h _x6 _x2 _x7 t h1 h12
  have h15 : ¬ p false 2 3 := fun t => c262 h _x6 _x1 _x7 t h13 h12
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  exact c3212 h h16 h17 h7 _x35 _x39 _x34 h3 h5 _x40 _x36 _x41
theorem c3215 (_x18 : p false 3 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 _x14 _x19 t
  have h1 : ¬ p false 1 6 := fun t => c484 h _x6 _x4 _x19 _x14 _x7 t
  have h2 : ¬ p false 4 6 := fun t => c386 h _x6 _x1 _x7 _x14 _x19 t
  have h3 : ¬ p false 3 5 := fun t => c266 h _x6 _x1 _x7 _x14 t _x18
  have h4 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 _x7 _x14 t _x18
  have h5 : ¬ p false 2 6 := fun t => c700 h _x4 _x3 _x18 t _x14 _x19
  have h6 : ¬ p false 2 3 := fun t => c722 h _x6 _x4 _x19 _x14 t _x18
  exact c1712 h _x8 h6 h0 h3 h1 h5 h2 h4
theorem c3216 (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c484 h _x6 _x4 _x19 _x14 _x7 t
  have h1 : ¬ p false 2 6 := fun t => c498 h _x6 _x5 _x19 _x9 _x7 t
  have h2 : ¬ p false 2 3 := fun t => c114 h _x5 _x3 t _x7 _x9 _x19
  exact c2048 h _x3 h2 h1 _x20 h0 _x5 _x21 _x13 _x9 _x7 _x4 _x14
theorem c3217 (_x12 : ¬ p false 2 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x36 : p true 2 6) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c1712 h _x8 _x12 _x16 _x17 _x11 t _x20 _x21)
  have h4 : ¬ p true 1 5 := fun t => c837 h t _x30 h1 h2 _x36 h0
  have h5 : ¬ p false 1 5 := fun t => c410 h _x6 _x1 t _x19 _x13 h3
  exact c10 h h5 h4
theorem c3218 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c571 h t _x24 _x38 _x31 _x30 _x41
  have h1 : ¬ p true 0 4 := fun t => c557 h t _x24 _x29 _x31 _x42 _x41
  have h2 : ¬ p true 0 1 := fun t => c537 h _x24 t _x31 _x42 _x41 _x37
  have h3 : ¬ p true 0 5 := fun t => c583 h t _x24 _x39 _x41 _x30 _x31
  exact c946 h h2 h1 h3 h0 _x28 _x33 _x34 _x35
theorem c3219 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c956 h _x22 _x24 _x25 t _x28 _x33 _x34 _x35)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c961 h _x22 _x24 _x25 t _x28 _x33 _x34 _x35)
  exact c611 h h0 h1 _x31 _x29 _x37 _x41
theorem c3220 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3219 h t _x25 _x24 _x33 _x31 _x28 _x34 _x37 _x41 _x35 _x29)
  have h1 : ¬ p true 0 6 := fun t => c527 h t h0 _x31 _x38 _x37 _x41
  have h2 : ¬ p true 0 5 := fun t => c543 h t h0 _x32 _x41 _x37 _x38
  exact c941 h _x24 _x25 h2 h1 _x28 _x33 _x34 _x35
theorem c3221 (_x36 : p true 2 6) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 5 := fun t => c3174 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c3199 h t _x36 _x41 h0 h2 _x7 _x6 _x5 _x4 _x3 _x1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c386 h _x6 _x1 _x7 h1 h5 t
  have h7 : ¬ p false 1 6 := fun t => c484 h _x6 _x4 h5 h1 _x7 t
  have h8 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 h1 h5 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : ¬ p false 3 6 := fun t => c3215 h t h5 h1 h2 _x7 _x6 _x4 _x3 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c3214 h h12 t h4 _x36 _x41 h0 h2 _x7 _x6 _x4 _x3 _x2 _x1
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c382 h _x6 _x1 _x7 h14 h5 t
  have h16 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h14 h5 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h19 : ¬ p false 1 4 := fun t => c3216 h t h15 h14 h6 h5 h1 _x7 _x6 _x5 _x4 _x3
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c787 h h20 t _x36 h17 h18 h10
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c3217 h t h20 h16 h15 h14 h8 h7 h6 h5 _x36 h2 _x6 _x1)
  have h23 : ¬ p false 1 5 := fun t => c116 h _x4 _x3 h22 _x7 t h5
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h25 : ¬ p true 2 3 := fun t => c837 h h24 h20 h10 t _x36 h17
  have h26 : ¬ p true 0 3 := fun t => c3218 h t h25 h24 h21 h20 h18 h17 h13 h12 h10 _x41 h0 h3
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c3220 h t h26 h25 h24 h21 h18 h13 h10 h9 _x41 h0 h3)
  have h28 : ¬ p true 0 1 := fun t => c547 h h27 t h9 h17 h18 h10
  have h29 : ¬ p true 0 6 := fun t => c587 h t h27 h20 h3 h18 h17
  exact c3190 h h28 h29 h26 h25 h21 h18 h9 h13 _x41 h0 h3
theorem c3222 (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t h0 _x7 _x14
  have h2 : ¬ p false 3 5 := fun t => c128 h _x4 _x3 t _x14 _x7 h0
  have h3 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 h0 _x7 _x14 t
  have h4 : ¬ p false 3 6 := fun t => c248 h _x4 _x3 t _x15 _x7 h0
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  exact c2232 h _x30 h5 h6 h8 _x40 _x41 h7
theorem c3223 (_x9 : p false 1 4) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 _x14
  have h1 : ¬ p false 3 5 := fun t => c128 h _x4 _x3 t _x14 _x7 _x9
  have h2 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 _x7 _x14 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  exact c2322 h _x34 h3 h4 _x39 _x40 _x41 h5
theorem c3224 (_x12 : ¬ p false 2 3) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 6 := fun t => c388 h _x4 _x1 _x7 _x14 _x21 t
  have h1 : ¬ p false 3 6 := fun t => c268 h _x3 _x1 _x7 _x14 _x21 t
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c1612 h _x8 _x12 _x17 h1 _x9 t _x19 h0)
  have h4 : ¬ p false 1 5 := fun t => c474 h _x6 _x4 h3 _x7 t _x21
  have h5 : ¬ p false 1 6 := fun t => c3183 h t _x39 h3 _x40 _x41 _x14 _x7 _x6 _x4 _x3 _x1
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c859 h h7 h6 _x40 _x34 h2 _x39
theorem c3225 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c571 h t _x24 _x38 _x31 _x30 _x41
  have h1 : ¬ p true 0 5 := fun t => c559 h t _x24 _x29 _x32 _x41 _x40
  have h2 : ¬ p true 0 4 := fun t => c581 h t _x24 _x39 _x32 _x31 _x40
  have h3 : ¬ p true 0 1 := fun t => c545 h _x24 t _x32 _x41 _x40 _x38
  exact c944 h h3 h2 h1 h0 _x28 _x33 _x35 _x36
theorem c3226 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c954 h _x22 _x24 _x25 t _x28 _x33 _x35 _x36)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c959 h _x22 _x24 _x25 t _x28 _x33 _x35 _x36)
  exact c611 h h0 h1 _x31 _x29 _x37 _x41
theorem c3227 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3226 h t _x25 _x24 _x33 _x28 _x31 _x37 _x36 _x41 _x35 _x29)
  have h1 : ¬ p true 0 6 := fun t => c531 h t h0 _x31 _x40 _x37 _x39
  have h2 : ¬ p true 0 5 := fun t => c543 h t h0 _x32 _x41 _x37 _x38
  exact c939 h _x24 _x25 h2 h1 _x28 _x33 _x35 _x36
theorem c3228 (_x21 : p false 5 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p false 1 4 := fun t => c3223 h t _x39 _x34 _x40 _x41 h0 _x7 _x6 _x5 _x4 _x3
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c3222 h t _x40 h2 _x41 h0 _x7 _x6 _x5 _x4 _x3)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h5 : ¬ p false 3 5 := fun t => c272 h _x3 _x1 _x7 h2 _x21 t
  have h6 : ¬ p false 4 5 := fun t => c392 h _x4 _x1 _x7 h2 _x21 t
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c3224 h t h6 h5 _x21 h1 _x39 _x34 _x40 _x41 h0 _x8 _x7 _x6 _x4 _x3 _x1)
  have h9 : ¬ p false 1 6 := fun t => c356 h _x5 _x3 h8 _x7 t _x21
  have h10 : ¬ p false 1 5 := fun t => c354 h _x6 _x3 h8 _x7 t _x21
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : ¬ p true 1 2 := fun t => c759 h h11 t _x34 _x40 h7 _x39
  have h14 : ¬ p true 2 3 := fun t => c859 h h11 h12 _x40 _x34 t _x39
  have h15 : ¬ p true 0 3 := fun t => c3225 h t h14 h13 h12 h11 h7 _x39 h3 _x40 _x36 _x41 _x35 h4
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c3227 h t h15 h14 h13 h12 h11 h7 _x37 _x39 _x40 _x36 _x41 _x35 h4)
  have h17 : ¬ p true 0 6 := fun t => c603 h t h16 _x40 h12 h4 _x39
  have h18 : ¬ p true 0 1 := fun t => c541 h h16 t h11 _x39 h7 _x40
  exact c2149 h h11 h13 h18 h12 _x34 h16 h17 h14 _x36 _x37 h7 _x39 _x41
theorem c3229 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c567 h t _x24 _x37 _x40 _x31 _x32
  exact c2279 h _x24 _x35 _x28 _x33 _x31 h0 _x30 _x36 _x39 _x40 _x41 _x42
theorem c3230 (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c2173 h t _x33 _x35 _x31 _x28 _x25 _x27 _x36 _x37 _x41 _x42)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c3226 h t _x25 _x24 _x33 _x28 _x31 _x37 _x36 _x41 _x35 _x29)
  exact c517 h h0 h1 _x30 _x37 _x39 _x42
theorem c3231 (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3229 h t _x33 _x32 _x31 _x28 _x42 _x37 _x39 _x30 _x40 _x36 _x41 _x35
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c3230 h t _x27 h0 _x33 _x31 _x28 _x42 _x37 _x39 _x30 _x36 _x41 _x35 _x29)
  have h2 : ¬ p true 0 1 := fun t => c513 h h1 t _x29 _x39 _x42 _x40
  have h3 : ¬ p true 0 5 := fun t => c597 h t h1 _x37 _x29 _x32 _x42
  exact c949 h h2 h0 h3 _x27 _x28 _x33 _x35 _x36
theorem c3232 (_x37 : p true 3 4) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c3222 h t _x40 h1 _x41 h0 _x7 _x6 _x5 _x4 _x3)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p false 5 6 := fun t => c3228 h t _x37 _x39 _x34 _x40 _x36 _x41 _x35 _x8 _x7 _x6 _x5 _x4 _x3 _x1
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c2332 h _x37 t h5 _x41 _x40 _x39
  have h7 : ¬ p true 1 2 := fun t => c761 h h3 t _x34 _x40 h5 _x39
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : ¬ p false 1 5 := fun t => c362 h _x6 _x3 h8 t _x7 h1
  have h10 : ¬ p false 1 6 := fun t => c364 h _x6 _x3 h8 h0 _x7 t
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : ¬ p true 2 3 := fun t => c859 h h12 h11 _x40 _x34 t _x39
  have h14 : ¬ p true 0 3 := fun t => c3229 h t h13 h12 h11 h7 h5 _x37 _x39 h2 _x40 _x36 _x41 _x35
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c3231 h t h13 h12 h11 h7 h5 _x37 _x39 h2 _x40 _x36 _x41 _x35 h3)
  have h16 : ¬ p true 0 1 := fun t => c503 h h15 t h3 _x37 _x40 h5
  have h17 : ¬ p true 0 4 := fun t => c595 h h15 t _x37 h3 h11 h5
  have h18 : ¬ p true 0 5 := fun t => c611 h h15 t h11 h3 _x37 _x41
  exact c959 h h16 h14 h17 h18 h7 h13 _x35 _x36
theorem c3233 (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c124 h _x5 _x3 _x16 t _x7 _x10
  have h1 : ¬ p false 2 3 := fun t => c140 h _x5 _x4 _x16 t _x7 _x10
  exact c1612 h _x8 h1 _x17 _x18 _x9 h0 _x19 _x20
theorem c3234 (_x33 : p true 2 3) (_x31 : p true 1 5) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 1 6 := fun t => c859 h t _x31 _x40 _x34 _x33 _x39
  have h1 : ¬ p true 5 6 := fun t => c829 h _x31 _x30 _x34 _x33 _x39 t
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h4 : ¬ p false 2 3 := fun t => c306 h _x3 _x1 h2 h3 _x14 t
  exact c3224 h h4 _x19 _x17 h3 _x9 _x39 _x34 _x40 _x41 _x14 _x8 _x7 _x6 _x4 _x3 _x1
theorem c3235 (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c939 h _x24 _x25 t _x27 _x28 _x33 _x35 _x36)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c954 h t _x24 _x25 _x27 _x28 _x33 _x35 _x36)
  exact c523 h h0 h1 _x30 _x41 _x39 _x38
theorem c3236 (_x39 : p true 3 6) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c3222 h t _x40 h1 _x41 h0 _x7 _x6 _x5 _x4 _x3)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p false 1 4 := fun t => c3223 h t _x39 _x34 _x40 _x41 h0 _x7 _x6 _x5 _x4 _x3
  have h5 : ¬ p true 3 4 := fun t => c3232 h t _x39 _x34 _x40 _x36 _x41 _x35 _x8 _x7 _x6 _x5 _x4 _x3 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c720 h _x5 _x4 h6 t h1 h0
  have h8 : ¬ p false 3 5 := fun t => c718 h _x6 _x4 h6 t h0 h1
  have h9 : ¬ p false 4 5 := fun t => c686 h _x6 _x3 h6 t h0 h1
  have h10 : ¬ p false 4 6 := fun t => c688 h _x5 _x3 h6 t h1 h0
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h12 : ¬ p false 1 5 := fun t => c3233 h t h10 h9 h8 h7 h6 h4 _x8 _x7 _x5 _x4 _x3
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c3234 h t h13 h9 h8 h4 _x39 _x34 h2 _x40 _x41 h0 _x8 _x7 _x6 _x4 _x3 _x1
  have h15 : ¬ p true 1 2 := fun t => c763 h h13 t _x34 _x41 _x39 h11
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 1 6 := fun t => c178 h _x4 _x1 t h1 h16 h6
  have h18 : ¬ p false 5 6 := fun t => c714 h _x6 _x4 h6 h16 h0 t
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h21 : ¬ p true 0 3 := fun t => c3225 h t h14 h15 h13 h19 h11 _x39 h2 _x40 _x36 _x41 _x35 h3
  have h22 : ¬ p true 0 6 := fun t => c2371 h h2 t h11 _x39 _x40 _x41 h20
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c3235 h t h22 h21 h15 h14 h11 _x39 h2 _x36 _x41 _x35)
  have h24 : ¬ p true 0 5 := fun t => c607 h t h23 _x41 h19 h3 h11
  exact c2253 h h13 h24 h23 h3 _x34 h22 _x36 h11 _x39 _x41 h20
theorem c3237 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c571 h t _x24 _x38 _x31 _x30 _x41
  have h1 : ¬ p true 0 4 := fun t => c557 h t _x24 _x29 _x31 _x42 _x41
  have h2 : ¬ p true 0 5 := fun t => c559 h t _x24 _x29 _x32 _x41 _x40
  exact c2173 h h2 _x33 _x35 _x31 _x28 h1 h0 _x36 _x37 _x41 _x42
theorem c3238 (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c791 h _x32 _x29 t _x34 _x40 _x42
  have h1 : ¬ p true 1 2 := fun t => c755 h _x32 t _x34 _x37 _x38 _x42
  have h2 : ¬ p true 0 4 := fun t => c2164 h _x32 _x34 t _x27 _x29 _x36 _x37 _x38 _x40 _x41 _x42
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c2173 h t h0 _x35 _x31 h1 h2 _x27 _x36 _x37 _x41 _x42)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c3226 h t h2 _x24 h0 h1 _x31 _x37 _x36 _x41 _x35 _x29)
  exact c505 h h3 h4 _x29 _x37 _x41 _x42
theorem c3239 (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c3222 h t _x40 h1 _x41 h0 _x7 _x6 _x5 _x4 _x3)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p true 3 6 := fun t => c3236 h t _x34 _x40 _x36 _x41 _x35 _x8 _x7 _x6 _x5 _x4 _x3 _x1
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c366 h _x5 _x3 h5 t _x7 h0
  have h7 : ¬ p false 3 5 := fun t => c266 h _x6 _x1 _x7 h0 t h5
  have h8 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 _x7 h0 t h5
  have h9 : ¬ p false 1 5 := fun t => c368 h _x5 _x3 h5 h1 _x7 t
  have h10 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 h1 h5 t
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h16 : ¬ p true 1 2 := fun t => c755 h h11 t _x34 h15 h12 h13
  have h17 : ¬ p true 2 3 := fun t => c791 h h11 h3 t _x34 _x40 h13
  have h18 : ¬ p true 0 3 := fun t => c3237 h t h17 h16 h15 h14 h13 h12 h11 h2 _x40 _x36 _x41 _x35 h3
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c3238 h t h18 h15 h14 h13 h12 h11 _x34 _x40 _x36 _x41 _x35 h3)
  have h20 : ¬ p true 0 1 := fun t => c503 h h19 t h3 h15 _x40 h13
  have h21 : ¬ p true 0 4 := fun t => c595 h h19 t h15 h3 h14 h13
  have h22 : ¬ p true 0 5 := fun t => c611 h h19 t h14 h3 h15 _x41
  exact c2344 h _x34 h22 h18 h21 h3 _x35 h17 h20 h2 h12 _x41 h13
theorem c3240 (_x10 : p false 1 5) (_x13 : p false 2 4) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 6 := fun t => c288 h _x3 _x1 _x10 _x14 _x15 t
  have h1 : ¬ p false 3 5 := fun t => c362 h _x6 _x3 t _x10 _x7 _x15
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  exact c3186 h _x10 h3 h2 _x13 _x40 _x41 _x7 _x6 _x5 _x4 _x3
theorem c3241 (_x24 : p true 0 3) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c571 h t _x24 _x38 _x31 _x30 _x41
  have h1 : ¬ p true 0 5 := fun t => c559 h t _x24 _x29 _x32 _x41 _x40
  have h2 : ¬ p true 0 4 := fun t => c581 h t _x24 _x39 _x32 _x31 _x40
  have h3 : ¬ p true 0 1 := fun t => c545 h _x24 t _x32 _x41 _x40 _x38
  exact c943 h h3 h2 h1 h0 _x28 _x34 _x35 _x36
theorem c3242 (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c938 h _x24 _x25 t _x27 _x28 _x34 _x35 _x36)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c953 h t _x24 _x25 _x27 _x28 _x34 _x35 _x36)
  exact c523 h h0 h1 _x30 _x41 _x39 _x38
theorem c3243 (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3242 h t _x27 _x24 _x28 _x38 _x39 _x34 _x30 _x36 _x41 _x35)
  have h1 : ¬ p true 0 1 := fun t => c541 h h0 t _x32 _x39 _x38 _x40
  have h2 : ¬ p true 0 5 := fun t => c607 h t h0 _x41 _x32 _x29 _x38
  exact c948 h h1 _x24 h2 _x27 _x28 _x34 _x35 _x36
theorem c3244 (_x33 : p true 2 3) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c747 h _x32 t _x33 _x38 _x40 _x41
  have h1 : ¬ p true 0 3 := fun t => c3241 h t h0 _x38 _x32 _x39 _x31 _x34 _x30 _x40 _x36 _x41 _x35 _x29
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c3243 h t h1 h0 _x38 _x32 _x39 _x34 _x30 _x40 _x36 _x41 _x35 _x29)
  have h3 : ¬ p true 0 5 := fun t => c611 h h2 t _x31 _x29 _x37 _x41
  have h4 : ¬ p true 0 4 := fun t => c603 h h2 t _x40 _x31 _x29 _x39
  have h5 : ¬ p true 0 1 := fun t => c507 h h2 t _x29 _x38 _x40 _x41
  exact c2119 h _x32 h4 _x34 h5 h2 h3 h0 _x31 _x33 _x36 _x37 _x40 _x41
theorem c3245 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c571 h t _x24 _x38 _x31 _x30 _x41
  have h1 : ¬ p true 0 5 := fun t => c559 h t _x24 _x29 _x32 _x41 _x40
  have h2 : ¬ p true 0 4 := fun t => c581 h t _x24 _x39 _x32 _x31 _x40
  have h3 : ¬ p true 0 1 := fun t => c545 h _x24 t _x32 _x41 _x40 _x38
  exact c942 h h3 h2 h1 h0 _x33 _x34 _x35 _x36
theorem c3246 (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c2308 h t _x32 _x33 _x35 _x34 _x27 _x30 _x36 _x38 _x39 _x40 _x41
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c937 h _x24 t h0 _x27 _x33 _x34 _x35 _x36)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c947 h t _x24 h0 _x27 _x33 _x34 _x35 _x36)
  exact c541 h h1 h2 _x32 _x39 _x38 _x40
theorem c3247 (_x38 : p true 3 5) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c3244 h t _x38 _x32 _x39 _x37 _x31 _x34 _x30 _x40 _x36 _x41 _x35 _x29
  have h1 : ¬ p true 0 3 := fun t => c3245 h t h0 _x38 _x32 _x39 _x31 _x34 _x30 _x40 _x36 _x41 _x35 _x29
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c3246 h t h1 h0 _x38 _x32 _x39 _x34 _x30 _x40 _x36 _x41 _x35)
  have h3 : ¬ p true 0 5 := fun t => c611 h h2 t _x31 _x29 _x37 _x41
  have h4 : ¬ p true 0 4 := fun t => c603 h h2 t _x40 _x31 _x29 _x39
  have h5 : ¬ p true 0 1 := fun t => c507 h h2 t _x29 _x38 _x40 _x41
  exact c957 h h5 h1 h4 h3 h0 _x34 _x35 _x36
theorem c3248 (_x33 : p true 2 3) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c751 h _x31 t _x33 _x39 _x41 _x40
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c2290 h _x29 _x31 h0 _x34 t _x30 _x36 _x39 _x40 _x41 _x42)
  have h2 : ¬ p true 0 1 := fun t => c503 h h1 t _x29 _x37 _x40 _x42
  have h3 : ¬ p true 0 4 := fun t => c595 h h1 t _x37 _x29 _x31 _x42
  have h4 : ¬ p true 0 5 := fun t => c611 h h1 t _x31 _x29 _x37 _x41
  exact c2119 h _x32 h3 _x34 h2 h1 h4 h0 _x31 _x33 _x36 _x37 _x40 _x41
theorem c3249 (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c2205 h t _x33 _x35 _x31 _x34 _x25 _x27 _x29 _x36 _x39 _x40 _x41
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c952 h h0 t _x25 _x27 _x33 _x34 _x35 _x36)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c942 h h0 _x25 t _x27 _x33 _x34 _x35 _x36)
  exact c559 h h2 h1 _x29 _x32 _x41 _x40
theorem c3250 (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3249 h t _x27 _x33 _x32 _x39 _x31 _x34 _x40 _x36 _x41 _x35 _x29)
  have h1 : ¬ p true 0 1 := fun t => c513 h h0 t _x29 _x39 _x42 _x40
  have h2 : ¬ p true 0 5 := fun t => c597 h t h0 _x37 _x29 _x32 _x42
  have h3 : ¬ p true 0 3 := fun t => c561 h h0 t _x29 _x32 _x42 _x40
  exact c2167 h _x33 _x34 h2 h3 h1 _x27 _x29 _x36 _x39 _x40 _x41
theorem c3251 (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3250 h t _x33 _x42 _x32 _x39 _x37 _x31 _x34 _x40 _x36 _x41 _x35 _x29)
  have h1 : ¬ p true 0 1 := fun t => c503 h h0 t _x29 _x37 _x40 _x42
  have h2 : ¬ p true 0 4 := fun t => c595 h h0 t _x37 _x29 _x31 _x42
  have h3 : ¬ p true 0 5 := fun t => c611 h h0 t _x31 _x29 _x37 _x41
  have h4 : ¬ p true 0 3 := fun t => c555 h h0 t _x29 _x31 _x40 _x41
  exact c957 h h1 h4 h2 h3 _x33 _x34 _x35 _x36
theorem c3252 (_x39 : p true 3 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p false 1 6 := fun t => c3183 h t _x39 h0 _x40 _x41 h2 _x7 _x6 _x4 _x3 _x1
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c3247 h t h4 _x29 _x39 _x37 _x31 _x34 _x30 _x40 _x36 _x41 _x35
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c696 h _x4 _x3 h6 t h1 h0
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c3248 h t h8 h4 _x39 _x37 _x31 _x34 _x30 _x40 _x36 _x41 _x29
  exact c3251 h h9 h8 _x29 h4 _x39 _x37 _x31 _x34 _x40 _x36 _x41 _x35
theorem c3253 (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c2203 h _x32 _x28 _x42 _x31 _x34 t _x27 _x29 _x36 _x37 _x40 _x41)
  have h1 : ¬ p true 0 1 := fun t => c547 h h0 t _x32 _x42 _x38 _x37
  have h2 : ¬ p true 0 5 := fun t => c597 h t h0 _x37 _x29 _x32 _x42
  have h3 : ¬ p true 0 3 := fun t => c561 h h0 t _x29 _x32 _x42 _x40
  exact c948 h h1 h3 h2 _x27 _x28 _x34 _x35 _x36
theorem c3254 (_x33 : p true 2 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c747 h _x32 t _x33 _x38 _x40 _x41
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c3253 h t h0 _x42 _x38 _x32 _x37 _x31 _x34 _x40 _x36 _x41 _x35 _x29)
  have h2 : ¬ p true 0 1 := fun t => c503 h h1 t _x29 _x37 _x40 _x42
  have h3 : ¬ p true 0 4 := fun t => c595 h h1 t _x37 _x29 _x31 _x42
  have h4 : ¬ p true 0 5 := fun t => c611 h h1 t _x31 _x29 _x37 _x41
  exact c2119 h _x32 h3 _x34 h2 h1 h4 h0 _x31 _x33 _x36 _x37 _x40 _x41
theorem c3255 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c2309 h _x22 t _x32 _x33 _x35 _x34 _x27 _x30 _x36 _x38 _x42)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c952 h _x22 t _x25 _x27 _x33 _x34 _x35 _x36)
  exact c559 h h0 h1 _x29 _x32 _x41 _x40
theorem c3256 (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3255 h t _x25 _x27 _x33 _x42 _x38 _x32 _x34 _x30 _x40 _x36 _x41 _x35 _x29)
  have h1 : ¬ p true 0 3 := fun t => c525 h t h0 _x30 _x41 _x42 _x38
  have h2 : ¬ p true 0 5 := fun t => c543 h t h0 _x32 _x41 _x37 _x38
  exact c937 h h1 _x25 h2 _x27 _x33 _x34 _x35 _x36
theorem c3257 (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3256 h t _x27 _x33 _x42 _x38 _x32 _x37 _x34 _x30 _x40 _x36 _x41 _x35 _x29)
  have h1 : ¬ p true 0 1 := fun t => c547 h h0 t _x32 _x42 _x38 _x37
  have h2 : ¬ p true 0 5 := fun t => c597 h t h0 _x37 _x29 _x32 _x42
  exact c2309 h h1 h2 _x32 _x33 _x35 _x34 _x27 _x30 _x36 _x38 _x42
theorem c3258 (_x37 : p true 3 4) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 1 5 := fun t => c3240 h t h2 _x40 h1 _x41 h0 _x7 _x6 _x5 _x4 _x3 _x1
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c3222 h t _x40 h1 _x41 h0 _x7 _x6 _x5 _x4 _x3)
  have h6 : ¬ p true 3 6 := fun t => c3252 h t _x37 h4 _x34 h5 _x40 _x36 _x41 _x35 _x29 _x7 _x6 _x4 _x3 _x1
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c366 h _x5 _x3 h7 t _x7 h0
  have h9 : ¬ p false 3 5 := fun t => c266 h _x6 _x1 _x7 h0 t h7
  have h10 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 _x7 h0 t h7
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h14 : ¬ p true 2 3 := fun t => c3254 h t h13 h12 h11 _x37 h4 _x34 _x40 _x36 _x41 _x35 _x29
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c3257 h t h14 _x29 h13 h12 h11 _x37 _x34 h5 _x40 _x36 _x41 _x35)
  have h16 : ¬ p true 0 1 := fun t => c503 h h15 t _x29 _x37 _x40 h13
  have h17 : ¬ p true 0 5 := fun t => c611 h h15 t h4 _x29 _x37 _x41
  exact c2330 h _x29 _x35 h14 _x34 h17 h16 h15 h5 _x36 h12 _x40 h13
theorem c3259 (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c3222 h t _x40 h0 _x41 h1 _x7 _x6 _x5 _x4 _x3)
  have h4 : ¬ p true 2 4 := fun t => c3239 h t _x40 _x36 _x41 _x35 _x8 _x7 _x6 _x5 _x4 _x3 _x1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c3240 h t h5 _x40 h0 _x41 h1 _x7 _x6 _x5 _x4 _x3 _x1
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c3258 h t h4 _x40 _x36 _x41 _x35 h2 _x7 _x6 _x5 _x4 _x3 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c720 h _x5 _x4 h9 t h0 h1
  have h11 : ¬ p false 3 5 := fun t => c718 h _x6 _x4 h9 t h1 h0
  have h12 : ¬ p false 1 6 := fun t => c244 h _x6 _x3 h9 h5 _x7 t
  have h13 : ¬ p false 5 6 := fun t => c682 h _x6 _x3 h9 h5 h1 t
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h18 : ¬ p true 0 6 := fun t => c2371 h h3 t h15 h14 _x40 _x41 h17
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c2290 h h2 h7 t h4 h18 h3 _x36 h14 _x40 _x41 h17)
  have h20 : ¬ p true 2 3 := fun t => c753 h h3 h19 t h14 h17 _x40
  have h21 : ¬ p true 0 3 := fun t => c3245 h t h20 h15 h16 h14 h7 h4 h3 _x40 _x36 _x41 _x35 h2
  exact c3246 h h18 h21 h20 h15 h16 h14 h4 h3 _x40 _x36 _x41 _x35
theorem c3260 (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c757 h _x31 t _x34 _x37 _x39 _x42
  have h1 : ¬ p true 2 3 := fun t => c793 h _x31 _x29 t _x34 _x41 _x42
  have h2 : ¬ p true 0 4 := fun t => c2149 h _x32 h0 _x22 _x31 _x34 t _x27 h1 _x36 _x37 _x38 _x39 _x41
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c944 h _x22 h2 t _x27 h0 h1 _x35 _x36)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3226 h _x22 h2 t h1 h0 _x31 _x37 _x36 _x41 _x35 _x29)
  exact c565 h h3 h4 _x37 _x30 _x32 _x42
theorem c3261 (_x27 : ¬ p true 0 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c757 h _x31 t _x34 _x37 _x39 _x42
  have h1 : ¬ p true 2 3 := fun t => c793 h _x31 _x29 t _x34 _x41 _x42
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3260 h t _x27 _x38 _x34 _x31 _x30 _x42 _x39 _x37 _x32 _x36 _x41 _x35 _x29)
  have h3 : ¬ p true 0 4 := fun t => c547 h t h2 _x32 _x42 _x38 _x37
  have h4 : ¬ p true 0 5 := fun t => c543 h t h2 _x32 _x41 _x37 _x38
  exact c2173 h h4 h1 _x35 _x31 h0 h3 _x27 _x36 _x37 _x41 _x42
theorem c3262 (_x34 : p true 2 4) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x6 : p false 0 6) (_x4 : p false 0 4) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 2 3 := fun t => c793 h _x31 _x29 t _x34 _x41 _x42
  have h2 : ¬ p true 1 2 := fun t => c757 h _x31 t _x34 _x37 _x39 _x42
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h4 : ¬ p false 3 5 := fun t => c724 h _x6 _x4 _x19 t h3 h0
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c3261 h t h5 _x34 _x31 _x30 _x42 _x39 _x37 _x32 _x36 _x41 _x35 _x29)
  have h7 : ¬ p true 0 4 := fun t => c595 h h6 t _x37 _x29 _x31 _x42
  have h8 : ¬ p true 0 3 := fun t => c563 h h6 t _x37 _x30 _x31 _x42
  have h9 : ¬ p true 0 1 := fun t => c515 h h6 t _x30 _x37 h5 _x42
  exact c3226 h h9 h7 h8 h1 h2 _x31 _x37 _x36 _x41 _x35 _x29
theorem c3263 (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c2286 h _x22 _x35 t _x29 _x28 _x34 _x27 _x30 _x36 _x39 _x42)
  have h1 : ¬ p true 0 4 := fun t => c557 h t h0 _x29 _x31 _x42 _x41
  have h2 : ¬ p true 0 5 := fun t => c583 h t h0 _x39 _x41 _x30 _x31
  exact c2305 h _x22 h2 h1 _x32 _x28 _x34 _x27 _x30 _x36 _x37 _x42
theorem c3264 (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3263 h t _x27 _x28 _x34 _x31 _x30 _x42 _x39 _x37 _x32 _x36 _x41 _x35 _x29)
  have h1 : ¬ p true 0 4 := fun t => c547 h t h0 _x32 _x42 _x38 _x37
  have h2 : ¬ p true 0 3 := fun t => c525 h t h0 _x30 _x41 _x42 _x38
  exact c3242 h h1 _x27 h2 _x28 _x38 _x39 _x34 _x30 _x36 _x41 _x35
theorem c3265 (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3264 h t _x28 _x38 _x34 _x31 _x30 _x42 _x39 _x37 _x32 _x36 _x41 _x35 _x29)
  have h1 : ¬ p true 0 4 := fun t => c595 h h0 t _x37 _x29 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c611 h h0 t _x31 _x29 _x37 _x41
  have h3 : ¬ p true 0 3 := fun t => c563 h h0 t _x37 _x30 _x31 _x42
  have h4 : ¬ p true 0 1 := fun t => c515 h h0 t _x30 _x37 _x38 _x42
  exact c958 h h4 h3 h1 h2 _x28 _x34 _x35 _x36
theorem c3266 (_x26 : p true 0 5) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x28 : p true 1 2) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c565 h _x26 t _x37 _x30 _x32 _x42
  exact c2697 h _x37 _x36 _x33 _x28 _x27 _x38 h0 _x26 _x42 _x32 _x29 _x41
theorem c3267 (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x28 : p true 1 2) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c3266 h t _x27 _x33 _x28 _x38 _x30 _x42 _x37 _x32 _x36 _x41 _x29
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c2309 h t h0 _x32 _x33 _x35 _x34 _x27 _x30 _x36 _x38 _x42)
  have h2 : ¬ p true 0 4 := fun t => c547 h t h1 _x32 _x42 _x38 _x37
  have h3 : ¬ p true 0 3 := fun t => c525 h t h1 _x30 _x41 _x42 _x38
  exact c937 h h3 h2 h0 _x27 _x33 _x34 _x35 _x36
theorem c3268 (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x35 : ¬ p true 2 5) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c3265 h t _x38 _x29 _x34 _x31 _x30 _x42 _x39 _x37 _x32 _x36 _x41 _x35)
  have h1 : ¬ p true 2 3 := fun t => c745 h _x31 h0 t _x37 _x41 _x42
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c3267 h t h1 h0 _x38 _x34 _x30 _x42 _x37 _x32 _x36 _x41 _x35 _x29)
  have h3 : ¬ p true 0 4 := fun t => c595 h h2 t _x37 _x29 _x31 _x42
  have h4 : ¬ p true 0 5 := fun t => c611 h h2 t _x31 _x29 _x37 _x41
  have h5 : ¬ p true 0 3 := fun t => c563 h h2 t _x37 _x30 _x31 _x42
  have h6 : ¬ p true 0 1 := fun t => c515 h h2 t _x30 _x37 _x38 _x42
  exact c957 h h6 h5 h3 h4 h1 _x34 _x35 _x36
theorem c3269 (_x41 : p true 4 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 5 := fun t => c3174 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c3221 h t _x41 _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c3259 h t h4 _x41 h0 h2 _x7 _x6 _x5 _x4 _x3 _x1
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c484 h _x6 _x4 h7 h1 _x7 t
  have h9 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 h1 h7 t
  have h10 : ¬ p false 3 6 := fun t => c3215 h t h7 h1 h2 _x7 _x6 _x4 _x3 _x1
  have h11 : ¬ p false 5 6 := fun t => c392 h _x4 _x1 _x7 h5 t h7
  have h12 : ¬ p false 1 4 := fun t => c398 h _x6 _x1 t h7 h1 h5
  have h13 : ¬ p false 1 5 := fun t => c482 h _x6 _x4 h7 t _x7 h5
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h20 : ¬ p true 2 4 := fun t => c3262 h t h19 h18 h17 h16 h15 h14 h7 h4 _x41 h0 h3 _x6 _x4
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h22 : ¬ p false 3 5 := fun t => c694 h _x6 _x3 t h7 h21 h5
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h22 t)
  exact c3268 h h23 h20 h3 h0 h19 h18 h17 h16 h15 h14 h4 _x41
theorem c3270 (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 _x17 _x14 t _x20
  have h1 : ¬ p false 2 4 := fun t => c690 h _x6 _x3 _x17 _x14 t _x20
  exact c1812 h _x9 h1 _x16 _x19 _x11 h0 _x18 _x21
theorem c3271 (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c815 h _x32 _x29 _x38 _x40 t _x36
  have h1 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h2 : ¬ p true 2 3 := fun t => c801 h _x30 _x29 t _x36 _x42 _x40
  have h3 : ¬ p true 0 4 := fun t => c1999 h _x32 _x22 _x31 t _x35 _x36 _x37 _x38 _x39 _x40
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3193 h h3 t _x42 h1 h2 _x37 _x30 _x39 h0 _x40 _x35 _x29)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c946 h _x22 h3 t _x27 h1 h2 h0 _x35)
  exact c579 h h5 h4 _x39 _x32 _x30 _x40
theorem c3272 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c547 h t _x22 _x32 _x42 _x38 _x37
  have h1 : ¬ p true 0 3 := fun t => c549 h t _x22 _x32 _x42 _x40 _x37
  exact c3193 h h0 h1 _x42 _x28 _x33 _x37 _x30 _x39 _x34 _x40 _x35 _x29
theorem c3273 (_x36 : p true 2 6) (_x20 : p false 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p false 1 6 := fun t => c486 h _x5 _x4 _x20 t _x7 h0
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 h0 t _x20
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p false 4 5 := fun t => c386 h _x6 _x1 _x7 h0 t _x20
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p false 1 4 := fun t => c494 h _x6 _x5 h0 _x7 t _x20
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c801 h h8 _x29 t _x36 h4 h6
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c144 h _x4 _x1 _x7 h10 t _x20
  have h12 : ¬ p false 3 4 := fun t => c142 h _x6 _x1 _x7 h10 t _x20
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 h4 h6 h14
  have h16 : ¬ p false 3 5 := fun t => c3270 h t h12 h11 h1 h3 h5 h7 _x20 h0 _x6 _x4 _x3
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 2 4 := fun t => c815 h h2 _x29 h17 h6 t _x36
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c490 h _x6 _x5 t _x7 h19 _x20
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c3272 h t h18 h17 h15 h14 h13 h9 h2 h4 h6 h8 _x35 _x29
  have h23 : ¬ p true 0 4 := fun t => c1999 h h2 h22 h21 t _x35 _x36 h14 h17 h13 h6
  have h24 : p true 0 6 := Classical.byContradiction (fun t => c3271 h h22 t h21 h17 h14 h13 _x36 h2 h4 h6 h8 _x35 _x29)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3193 h h23 t h4 h15 h9 h14 h8 h13 h18 h6 _x35 _x29)
  exact c563 h h24 h25 h14 h8 h21 h4
theorem c3274 (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c954 h _x22 t _x25 _x27 _x28 _x33 _x35 _x36)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c944 h _x22 _x25 t _x27 _x28 _x33 _x35 _x36)
  exact c579 h h1 h0 _x39 _x32 _x30 _x40
theorem c3275 (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3274 h t _x22 _x27 _x39 _x28 _x33 _x36 _x32 _x40 _x30 _x35)
  have h1 : ¬ p true 0 5 := fun t => c597 h t h0 _x37 _x29 _x32 _x42
  have h2 : ¬ p true 0 3 := fun t => c561 h h0 t _x29 _x32 _x42 _x40
  exact c949 h _x22 h2 h1 _x27 _x28 _x33 _x35 _x36
theorem c3276 (_x27 : ¬ p true 0 6) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3275 h t _x27 _x39 _x28 _x33 _x37 _x36 _x32 _x42 _x40 _x30 _x35 _x29)
  have h1 : ¬ p true 0 4 := fun t => c547 h t h0 _x32 _x42 _x38 _x37
  have h2 : ¬ p true 0 3 := fun t => c549 h t h0 _x32 _x42 _x40 _x37
  have h3 : ¬ p true 0 5 := fun t => c539 h t h0 _x32 _x39 _x37 _x40
  exact c939 h h2 h1 h3 _x27 _x28 _x33 _x35 _x36
theorem c3277 (_x34 : p true 2 4) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x20 : p false 4 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 h0 t _x20
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 2 3 := fun t => c791 h _x32 _x29 t _x34 _x40 h2
  have h4 : ¬ p true 1 2 := fun t => c755 h _x32 t _x34 _x37 _x38 h2
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : ¬ p false 3 6 := fun t => c144 h _x4 _x1 _x7 h5 t _x20
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c3276 h t h7 h4 h3 _x38 _x37 _x36 _x32 h2 _x40 _x30 _x35 _x29)
  have h9 : ¬ p true 0 1 := fun t => c503 h h8 t _x29 _x37 _x40 h2
  have h10 : ¬ p true 0 4 := fun t => c595 h h8 t _x37 _x29 _x31 h2
  have h11 : ¬ p true 0 5 := fun t => c621 h h8 t _x40 _x37 _x29 _x32
  have h12 : ¬ p true 0 3 := fun t => c563 h h8 t _x37 _x30 _x31 h2
  exact c959 h h9 h12 h10 h11 h4 h3 _x35 _x36
theorem c3278 (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c2304 h t _x32 _x28 _x34 _x27 _x30 _x36 _x37 _x38 _x39 _x40 _x42
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c938 h _x24 h0 t _x27 _x28 _x34 _x35 _x36)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c2286 h t _x35 _x24 _x29 _x28 _x34 _x27 _x30 _x36 _x39 _x42)
  exact c517 h h1 h2 _x30 _x37 _x39 _x42
theorem c3279 (_x24 : ¬ p true 0 3) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3278 h t _x24 _x28 _x39 _x34 _x38 _x37 _x36 _x32 _x42 _x40 _x30 _x35 _x29)
  have h1 : ¬ p true 0 1 := fun t => c503 h h0 t _x29 _x37 _x40 _x42
  have h2 : ¬ p true 0 5 := fun t => c621 h h0 t _x40 _x37 _x29 _x32
  exact c2323 h _x29 _x35 _x28 _x34 h2 h1 h0 _x30 _x36 _x38 _x40 _x42
theorem c3280 (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3161 h t _x32 _x28 _x30 _x42 _x34 _x39 _x37 _x31 _x40 _x36
  exact c3279 h h0 _x28 _x29 _x39 _x34 _x38 _x37 _x36 _x32 _x42 _x40 _x30 _x35
theorem c3281 (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c581 h t _x24 _x39 _x32 _x31 _x40
  have h1 : ¬ p true 0 1 := fun t => c549 h _x24 t _x32 _x42 _x40 _x37
  have h2 : ¬ p true 0 5 := fun t => c579 h t _x24 _x39 _x32 _x30 _x40
  exact c942 h h1 h0 h2 _x27 _x33 _x34 _x35 _x36
theorem c3282 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c2309 h _x22 t _x32 _x33 _x35 _x34 _x27 _x30 _x36 _x38 _x42)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c952 h _x22 _x24 t _x27 _x33 _x34 _x35 _x36)
  exact c601 h h0 h1 _x37 _x39 _x32 _x31
theorem c3283 (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3281 h t _x27 _x33 _x39 _x34 _x31 _x37 _x36 _x32 _x42 _x40 _x30 _x35
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c3282 h t h0 _x27 _x33 _x39 _x34 _x31 _x38 _x37 _x36 _x32 _x42 _x30 _x35)
  have h2 : ¬ p true 0 4 := fun t => c547 h t h1 _x32 _x42 _x38 _x37
  have h3 : ¬ p true 0 5 := fun t => c539 h t h1 _x32 _x39 _x37 _x40
  exact c937 h h0 h2 h3 _x27 _x33 _x34 _x35 _x36
theorem c3284 (_x39 : p true 3 6) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c3280 h t _x39 _x34 _x31 _x38 _x37 _x36 _x32 _x42 _x40 _x30 _x35 _x29)
  have h1 : ¬ p true 2 3 := fun t => c753 h _x30 h0 t _x39 _x42 _x40
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c3283 h t h1 _x39 _x34 _x31 _x38 _x37 _x36 _x32 _x42 _x40 _x30 _x35)
  have h3 : ¬ p true 0 1 := fun t => c503 h h2 t _x29 _x37 _x40 _x42
  have h4 : ¬ p true 0 5 := fun t => c621 h h2 t _x40 _x37 _x29 _x32
  exact c2330 h _x29 _x35 h1 _x34 h4 h3 h2 _x30 _x36 _x38 _x40 _x42
theorem c3285 (_x7 : p false 1 2) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 3 := fun t => c3082 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p true 2 5 := fun t => c3174 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c3269 h t _x7 _x6 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c494 h _x6 _x5 h3 _x7 t h5
  have h7 : ¬ p false 4 5 := fun t => c386 h _x6 _x1 _x7 h3 t h5
  have h8 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 h3 t h5
  have h9 : ¬ p false 1 6 := fun t => c486 h _x5 _x4 h5 t _x7 h3
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h14 : ¬ p true 2 6 := fun t => c3273 h t h5 h2 h1 _x7 _x6 _x5 _x4 _x3 _x1
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c688 h _x5 _x3 t h5 h15 h3
  have h17 : ¬ p false 3 5 := fun t => c692 h _x4 _x3 t h3 h15 h5
  have h18 : ¬ p false 1 5 := fun t => c488 h _x5 _x4 h5 h15 _x7 t
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h22 : ¬ p true 2 4 := fun t => c3277 h t h21 h20 h19 h14 h13 h11 h10 h5 h2 h1 _x7 _x4 _x1
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h24 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 h23 h5 t
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  exact c3284 h h25 h1 h22 h21 h20 h19 h14 h13 h12 h11 h10 h2
theorem c3286 (_x21 : p false 5 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 5 := fun t => c550 h _x6 _x3 _x8 _x9 t _x21
  have h1 : ¬ p false 4 6 := fun t => c552 h _x5 _x3 _x8 _x9 t _x21
  have h2 : ¬ p false 3 6 := fun t => c588 h _x5 _x4 _x9 _x8 t _x21
  have h3 : ¬ p false 2 3 := fun t => c324 h _x5 _x2 t _x8 _x11 _x21
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  exact c2953 h _x34 _x36 h7 _x35 _x37 _x38 h5 h4 h6
theorem c3287 (_x40 : p true 4 5) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x11 : p false 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 4 6 := fun t => c2155 h _x29 _x30 _x37 _x38 _x39 _x40 t _x42
  have h2 : ¬ p true 2 3 := fun t => c2973 h _x34 _x42 t _x35 _x36 _x40 _x39 _x38 _x37
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  exact c204 h _x4 _x2 h4 h0 _x11 h3
theorem c3288 (_x39 : p true 3 6) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x11 : p false 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 _x37 _x39 _x42
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p true 4 5 := fun t => c3287 h t _x39 _x42 _x30 _x37 _x38 _x29 _x11 _x34 _x36 _x35 _x4 _x2
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t h0 h2 h4
  have h6 : ¬ p false 4 6 := fun t => c558 h _x5 _x3 h0 _x11 t h4
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  exact c2985 h _x29 _x42 _x34 h8 _x36 _x39 _x38 _x37 _x35 h7
theorem c3289 (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x11 : p false 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 5 6 := fun t => c3286 h t h2 _x37 _x38 h0 _x11 _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c3288 h t h4 _x30 _x37 _x38 _x29 _x11 _x34 _x36 _x35 h1 _x5 _x4 _x3 _x2
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c212 h _x3 _x2 t h2 _x11 h6
  have h8 : ¬ p false 3 5 := fun t => c592 h _x5 _x4 h2 _x11 h6 t
  have h9 : ¬ p false 4 5 := fun t => c618 h _x6 _x5 t h2 h0 h6
  have h10 : ¬ p false 2 6 := fun t => c222 h _x4 _x2 t h6 h0 h2
  have h11 : ¬ p false 2 3 := fun t => c208 h _x4 _x2 t h6 _x11 h2
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c1512 h _x7 h11 h7 h10 t h8 h9 h3)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h15 : ¬ p false 4 6 := fun t => c608 h _x5 _x4 t h6 h0 h13
  have h16 : ¬ p true 4 6 := fun t => c3002 h h4 t h14 _x36 h12 _x34 _x38 _x37 _x35
  exact c20 h h15 h16
theorem c3290 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c344 h _x3 _x2 t _x21 _x10 _x8
  have h1 : ¬ p false 4 6 := fun t => c608 h _x5 _x4 t _x18 _x8 _x10
  exact c1462 h _x7 _x12 _x14 h0 _x9 _x16 _x19 h1
theorem c3291 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c121 h t _x24 _x33 _x35 _x31 _x30
  have h1 : ¬ p true 0 2 := fun t => c93 h _x24 t _x34 _x30 _x31 _x38
  have h2 : ¬ p true 0 5 := fun t => c119 h t _x24 _x33 _x34 _x30 _x31
  exact c1148 h _x22 h1 h0 h2 _x32 _x39 _x41 _x42
theorem c3292 (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1153 h _x22 t _x24 _x26 _x32 _x39 _x41 _x42)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1143 h _x22 _x24 t _x26 _x32 _x39 _x41 _x42)
  exact c89 h h1 h0 _x33 _x38 _x31 _x30
theorem c3293 (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3291 h t _x22 _x41 _x31 _x39 _x33 _x42 _x30 _x38 _x32 _x34 _x35
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c3292 h t h0 _x22 _x41 _x31 _x39 _x33 _x42 _x30 _x38 _x32)
  have h2 : ¬ p true 0 2 := fun t => c75 h h1 t _x28 _x30 _x37 _x38
  have h3 : ¬ p true 0 4 := fun t => c141 h h1 t _x37 _x33 _x28 _x31
  exact c1158 h _x22 h2 h0 h3 _x32 _x39 _x41 _x42
theorem c3294 (_x37 : p true 3 4) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c3289 h t _x37 _x38 _x29 h1 _x34 _x36 _x35 _x7 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p true 5 6 := fun t => c787 h h3 h2 _x36 t _x38 _x37
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c560 h _x4 _x3 h0 h1 h5 t
  have h7 : ¬ p false 3 4 := fun t => c596 h _x5 _x4 t h0 h1 h5
  have h8 : ¬ p false 2 5 := fun t => c336 h _x3 _x2 t h5 h1 h0
  have h9 : ¬ p false 2 3 := fun t => c324 h _x5 _x2 t h0 h1 h5
  have h10 : ¬ p false 1 4 := fun t => c3286 h h5 t _x37 _x38 h0 h1 _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h13 : ¬ p true 3 6 := fun t => c781 h h3 h2 _x36 t _x38 h11
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c3290 h t h14 h10 h9 h8 h7 h6 h5 h0 _x7 _x5 _x4 _x3 _x2
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c847 h h16 h3 t _x36 h12 _x38
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c3293 h t h17 h16 h13 h12 h4 h3 _x37 _x38 _x32 _x34 _x35 h2)
  have h19 : ¬ p true 0 3 := fun t => c55 h t h18 h3 h11 _x35 h12
  have h20 : ¬ p true 0 4 := fun t => c63 h t h18 h16 _x38 h12 _x34
  have h21 : ¬ p true 0 5 := fun t => c51 h t h18 h3 _x37 h12 _x35
  have h22 : ¬ p true 0 2 := fun t => c57 h t h18 h3 h11 _x38 h12
  exact c1138 h h22 h19 h20 h21 _x32 h13 h17 h4
theorem c3295 (_x9 : p false 1 4) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x11 : p false 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 4 5 := fun t => c620 h _x6 _x5 t _x16 h0 _x11
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : ¬ p false 5 6 := fun t => c596 h _x5 _x4 _x16 h0 _x11 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 h0 _x11
  have h6 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 h0 _x16
  have h7 : ¬ p false 3 5 := fun t => c616 h _x6 _x5 t _x16 _x9 _x11
  have h8 : ¬ p false 2 3 := fun t => c206 h _x6 _x2 t _x16 _x9 _x11
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c1512 h _x7 h8 h5 h6 t h7 h1 h3)
  have h11 : ¬ p false 3 6 := fun t => c600 h _x5 _x4 _x16 t _x11 h10
  have h12 : ¬ p false 4 6 := fun t => c610 h _x6 _x5 h10 h0 _x16 t
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3025 h _x29 t _x4 _x38 h4 _x34 h13 h14 h2 _x16 _x35 h9)
  exact c3017 h h15 _x38 h4 _x34 h13 _x36 h14 h2 _x35 h9
theorem c3296 (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c606 h _x5 _x4 _x20 _x11 _x8 t
  have h1 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t _x8 _x11 _x20
  exact c1512 h _x7 h1 _x13 _x15 _x10 h0 _x19 _x21
theorem c3298 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1010 h _x22 t _x25 _x26 _x29 _x33 _x37 _x39)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c995 h _x22 _x25 _x26 t _x29 _x33 _x37 _x39)
  exact c451 h h1 h0 _x35 _x31 _x30 _x41
theorem c3299 (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3298 h t _x25 _x22 _x33 _x41 _x31 _x39 _x30 _x37 _x29 _x35)
  have h1 : ¬ p true 0 2 := fun t => c463 h h0 t _x36 _x41 _x30 _x31
  have h2 : ¬ p true 0 6 := fun t => c493 h t h0 _x31 _x30 _x34 _x36
  exact c1005 h _x22 h1 _x25 h2 _x29 _x33 _x37 _x39
theorem c3300 (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3299 h t _x22 _x33 _x41 _x31 _x39 _x30 _x37 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 2 := fun t => c437 h h0 t _x28 _x31 _x42 _x41
  have h2 : ¬ p true 0 6 := fun t => c471 h t h0 _x30 _x31 _x35 _x36
  have h3 : ¬ p true 0 5 := fun t => c489 h t h0 _x41 _x36 _x28 _x31
  exact c1000 h _x22 h1 h3 h2 _x29 _x33 _x37 _x39
theorem c3301 (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c3294 h t _x38 _x29 _x32 _x34 _x36 _x35 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c596 h _x5 _x4 h4 h0 h1 t
  have h6 : ¬ p false 4 5 := fun t => c620 h _x6 _x5 t h4 h0 h1
  have h7 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t h1 h0 h4
  have h8 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t h4 h0 h1
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h11 : ¬ p false 1 4 := fun t => c3295 h t h4 _x38 _x29 h1 _x34 _x36 _x35 _x7 _x6 _x5 _x4 _x2
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c781 h h12 h2 _x36 t _x38 h10
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c600 h _x5 _x4 h4 h14 h1 t
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p false 4 6 := fun t => c3296 h t h15 h8 h7 h6 h5 h0 h1 _x7 _x5 _x4 _x2
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c749 h h12 h2 t _x38 h9 h18
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c3300 h t h19 h18 h16 h13 h12 h9 h3 _x29 _x34 _x36 _x35 h2)
  have h21 : ¬ p true 0 2 := fun t => c401 h t h20 h12 h10 h9 _x36
  have h22 : ¬ p true 0 4 := fun t => c415 h t h20 h16 h9 _x36 _x34
  have h23 : ¬ p true 0 5 := fun t => c403 h t h20 h12 h18 _x36 _x35
  exact c3063 h h23 h22 h21 h19 h3 _x29 h13 _x36 h10 _x35 h12
theorem c3302 (_x9 : p false 1 4) (_x37 : p true 3 4) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x11 : p false 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 4 6 := fun t => c606 h _x5 _x4 t _x11 h0 _x17
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p false 4 5 := fun t => c604 h _x6 _x4 t _x17 h0 _x11
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c586 h _x6 _x4 _x9 h0 _x17 t
  have h6 : ¬ p false 3 6 := fun t => c592 h _x5 _x4 _x9 _x11 t _x17
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 _x37 h8 h7
  have h10 : ¬ p true 2 3 := fun t => c3011 h _x29 h8 h7 _x34 _x36 h2 h4 _x37 _x35 t
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  exact c326 h _x6 _x2 h12 _x17 h11 _x11
theorem c3303 (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c596 h _x5 _x4 t _x8 _x11 _x21
  have h1 : ¬ p false 2 3 := fun t => c324 h _x5 _x2 t _x8 _x11 _x21
  exact c1462 h _x7 h1 _x14 _x15 _x9 h0 _x19 _x20
theorem c3304 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c600 h _x5 _x4 t _x18 _x11 _x10
  have h1 : ¬ p false 2 3 := fun t => c328 h _x5 _x2 t _x18 _x11 _x10
  exact c1462 h _x7 h1 _x14 _x15 _x9 h0 _x19 _x20
theorem c3305 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c994 h _x22 _x25 _x26 t _x29 _x33 _x38 _x39)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3058 h _x26 _x25 t _x39 _x29 _x33 _x38 _x36 _x40 _x35 _x30)
  exact c451 h h0 h1 _x35 _x31 _x30 _x41
theorem c3306 (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3305 h t _x25 _x22 _x33 _x31 _x39 _x30 _x41 _x40 _x38 _x29 _x36 _x35)
  have h1 : ¬ p true 0 2 := fun t => c463 h h0 t _x36 _x41 _x30 _x31
  have h2 : ¬ p true 0 6 := fun t => c493 h t h0 _x31 _x30 _x34 _x36
  exact c1004 h _x22 h1 _x25 h2 _x29 _x33 _x38 _x39
theorem c3307 (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3306 h t _x22 _x33 _x31 _x39 _x30 _x41 _x40 _x38 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 2 := fun t => c437 h h0 t _x28 _x31 _x42 _x41
  have h2 : ¬ p true 0 6 := fun t => c471 h t h0 _x30 _x31 _x35 _x36
  have h3 : ¬ p true 0 5 := fun t => c489 h t h0 _x41 _x36 _x28 _x31
  exact c999 h _x22 h1 h3 h2 _x29 _x33 _x38 _x39
theorem c3308 (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3307 h t _x33 _x31 _x39 _x42 _x30 _x41 _x40 _x38 _x29 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c401 h t h0 _x30 _x40 _x42 _x36
  have h2 : ¬ p true 0 4 := fun t => c415 h t h0 _x31 _x42 _x36 _x34
  have h3 : ¬ p true 0 5 := fun t => c403 h t h0 _x30 _x41 _x36 _x35
  exact c3058 h h3 h2 h1 _x39 _x29 _x33 _x38 _x36 _x40 _x35 _x30
theorem c3309 (_x37 : p true 3 4) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x11 : p false 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p false 4 6 := fun t => c606 h _x5 _x4 t _x11 h0 h1
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p false 4 5 := fun t => c604 h _x6 _x4 t h1 h0 _x11
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p false 2 5 := fun t => c334 h _x6 _x2 t h1 h0 _x11
  have h7 : ¬ p false 2 6 := fun t => c338 h _x5 _x2 t _x11 h0 h1
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 1 4 := fun t => c3302 h t _x37 h1 _x29 _x11 _x34 _x36 _x35 h8 _x6 _x5 _x4 _x2
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p false 5 6 := fun t => c3303 h t h9 h6 h2 h4 h7 h0 _x11 _x7 _x5 _x4 _x2
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c775 h h10 h8 _x35 h12 t _x37
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c3304 h t h14 h9 h6 h2 h4 h7 _x11 _x7 _x5 _x4 _x2
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c837 h h16 h10 _x37 t _x36 h12
  exact c3308 h h17 h16 h8 h13 h12 h10 h3 h5 _x38 _x29 _x34 _x36 _x35
theorem c3310 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1011 h _x22 t _x25 _x26 _x29 _x33 _x37 _x38)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c996 h _x22 _x25 _x26 t _x29 _x33 _x37 _x38)
  exact c451 h h1 h0 _x35 _x31 _x30 _x41
theorem c3311 (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3310 h t _x25 _x22 _x33 _x30 _x31 _x37 _x41 _x38 _x29 _x35)
  have h1 : ¬ p true 0 2 := fun t => c463 h h0 t _x36 _x41 _x30 _x31
  have h2 : ¬ p true 0 6 := fun t => c493 h t h0 _x31 _x30 _x34 _x36
  exact c1006 h _x22 h1 _x25 h2 _x29 _x33 _x37 _x38
theorem c3312 (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3311 h t _x22 _x33 _x30 _x31 _x37 _x41 _x38 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 2 := fun t => c437 h h0 t _x28 _x31 _x42 _x41
  have h2 : ¬ p true 0 6 := fun t => c471 h t h0 _x30 _x31 _x35 _x36
  have h3 : ¬ p true 0 5 := fun t => c489 h t h0 _x41 _x36 _x28 _x31
  exact c1001 h _x22 h1 h3 h2 _x29 _x33 _x37 _x38
theorem c3313 (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3312 h t _x33 _x30 _x31 _x42 _x37 _x41 _x38 _x29 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c401 h t h0 _x30 _x40 _x42 _x36
  have h2 : ¬ p true 0 4 := fun t => c415 h t h0 _x31 _x42 _x36 _x34
  have h3 : ¬ p true 0 5 := fun t => c403 h t h0 _x30 _x41 _x36 _x35
  exact c3051 h h3 h2 h1 _x37 _x33 _x31 _x38 _x34 _x29 _x36 _x40
theorem c3314 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c993 h _x22 _x25 _x26 t _x29 _x37 _x38 _x39)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1008 h _x22 t _x25 _x26 _x29 _x37 _x38 _x39)
  exact c451 h h0 h1 _x35 _x31 _x30 _x41
theorem c3315 (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3314 h t _x25 _x22 _x39 _x30 _x31 _x37 _x41 _x38 _x29 _x35)
  have h1 : ¬ p true 0 2 := fun t => c463 h h0 t _x36 _x41 _x30 _x31
  have h2 : ¬ p true 0 6 := fun t => c493 h t h0 _x31 _x30 _x34 _x36
  exact c1003 h _x22 h1 _x25 h2 _x29 _x37 _x38 _x39
theorem c3316 (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3315 h t _x22 _x39 _x30 _x31 _x37 _x41 _x38 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 2 := fun t => c437 h h0 t _x28 _x31 _x42 _x41
  have h2 : ¬ p true 0 6 := fun t => c471 h t h0 _x30 _x31 _x35 _x36
  have h3 : ¬ p true 0 5 := fun t => c489 h t h0 _x41 _x36 _x28 _x31
  exact c998 h _x22 h1 h3 h2 _x29 _x37 _x38 _x39
theorem c3317 (_x30 : p true 1 4) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c3313 h t _x30 _x31 _x42 _x37 _x41 _x40 _x38 _x29 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 3 6 := fun t => c829 h _x31 _x30 _x34 h0 t _x42
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3316 h t h1 _x30 _x31 _x42 _x37 _x41 _x38 _x29 _x34 _x36 _x35 _x28)
  have h3 : ¬ p true 0 2 := fun t => c401 h t h2 _x30 _x40 _x42 _x36
  have h4 : ¬ p true 0 4 := fun t => c415 h t h2 _x31 _x42 _x36 _x34
  have h5 : ¬ p true 0 5 := fun t => c403 h t h2 _x30 _x41 _x36 _x35
  exact c3068 h h5 h4 h3 _x29 _x37 h1 _x38 _x36 _x40 _x35 _x30
theorem c3318 (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 3 5 := fun t => c3301 h t _x29 _x32 _x34 _x36 _x35 _x7 _x6 _x5 _x4 _x3 _x2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 4 5 := fun t => c604 h _x6 _x4 t h4 h2 h0
  have h6 : ¬ p false 4 6 := fun t => c606 h _x5 _x4 t h0 h2 h4
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h9 : ¬ p true 3 4 := fun t => c3309 h t h3 _x29 h0 _x34 _x36 _x35 _x7 _x6 _x5 _x4 _x2
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c596 h _x5 _x4 h10 h2 h0 t
  have h12 : ¬ p false 1 5 := fun t => c598 h _x6 _x4 h10 h4 t h0
  have h13 : ¬ p false 1 4 := fun t => c616 h _x6 _x5 h4 h10 t h0
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  exact c3317 h h16 h15 h1 h14 h9 h8 h7 h3 _x29 _x34 _x36 _x35
theorem c3319 (_x10 : p false 1 5) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c584 h _x4 _x3 t _x21 _x10 _x9
  have h1 : ¬ p false 2 6 := fun t => c464 h _x4 _x2 t _x21 _x10 _x9
  exact c1412 h _x7 _x13 _x14 h1 _x8 _x16 _x17 h0
theorem c3320 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3149 h _x26 t _x22 _x32 _x37 _x31 _x42 _x39 _x41 _x35 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1148 h _x22 t _x25 _x26 _x32 _x39 _x41 _x42)
  exact c81 h h0 h1 _x28 _x31 _x40 _x37
theorem c3321 (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3320 h t _x25 _x22 _x39 _x41 _x40 _x31 _x37 _x42 _x29 _x32 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c95 h h0 t _x34 _x37 _x29 _x31
  have h2 : ¬ p true 0 3 := fun t => c107 h h0 t _x29 _x28 _x34 _x40
  exact c1158 h _x22 h1 h2 _x25 _x32 _x39 _x41 _x42
theorem c3322 (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3321 h t _x22 _x39 _x41 _x40 _x31 _x37 _x42 _x29 _x32 _x34 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c113 h h0 t _x29 _x31 _x35 _x34
  have h2 : ¬ p true 0 5 := fun t => c137 h t h0 _x34 _x33 _x29 _x31
  exact c3149 h h2 h1 _x22 _x32 _x37 _x31 _x42 _x39 _x41 _x35 _x29
theorem c3323 (_x40 : p true 4 5) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 _x36 t _x40 _x38
  have h2 : ¬ p true 3 6 := fun t => c779 h _x31 _x28 _x36 t _x37 _x40
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c208 h _x4 _x2 t h3 h0 _x9
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c3322 h t h5 h2 h1 _x40 _x31 _x37 _x42 _x29 _x32 _x34 _x35 _x28)
  have h7 : ¬ p true 0 3 := fun t => c61 h t h6 _x31 _x35 _x34 _x37
  have h8 : ¬ p true 0 4 := fun t => c63 h t h6 _x31 _x38 h5 _x34
  have h9 : ¬ p true 0 5 := fun t => c39 h t h6 _x29 _x37 _x34 _x35
  have h10 : ¬ p true 0 2 := fun t => c41 h t h6 _x29 _x37 _x40 _x35
  exact c1138 h h10 h7 h8 h9 _x32 h2 h1 _x42
theorem c3324 (_x9 : p false 1 4) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c3318 h t _x32 _x34 _x36 _x35 _x7 _x6 _x5 _x4 _x3 _x2)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 4 := fun t => c444 h _x5 _x2 t _x9 h2 h0
  have h5 : ¬ p false 2 5 := fun t => c456 h _x4 _x2 t h0 h2 _x9
  have h6 : ¬ p false 3 5 := fun t => c576 h _x4 _x3 t h0 h2 _x9
  have h7 : ¬ p false 3 4 := fun t => c564 h _x5 _x3 t _x9 h2 h0
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p false 1 3 := fun t => c3286 h h0 _x9 h8 _x38 t h2 _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2
  have h10 : ¬ p false 1 5 := fun t => c3319 h t h9 h7 h6 h5 h4 _x9 h0 _x7 _x4 _x3 _x2
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c3323 h t h11 h8 _x9 _x42 _x38 h1 _x32 _x34 _x36 _x35 h3 _x4 _x2
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c458 h _x5 _x2 t h2 _x9 h13
  have h15 : ¬ p false 3 6 := fun t => c578 h _x5 _x3 t h2 _x9 h13
  exact c1412 h _x7 h4 h5 h14 h9 h7 h6 h15
theorem c3325 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1143 h _x22 t _x25 _x26 _x32 _x39 _x41 _x42)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1148 h _x22 t _x25 _x26 _x32 _x39 _x41 _x42)
  exact c77 h h0 h1 _x28 _x30 _x40 _x38
end A5.SevenCert
