import A5Seven077
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c16880 (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 4 6 := fun t => c409 h h3 h4 h1 h5 h2 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 h0 _x8 t h7
  have h9 : ¬ p false 0 6 := fun t => c190 h t _x2 h0 _x8 _x16 h7
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : ¬ p true 0 3 := fun t => c289 h t h4 h1 h5 h2 h10
  have h13 : ¬ p true 2 3 := fun t => c287 h h11 h4 h1 h5 t h10
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : ¬ p false 1 6 := fun t => c200 h h14 _x2 h0 t h7 _x16
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c421 h h3 h4 h17 h2 h5 t
  have h19 : ¬ p true 2 4 := fun t => c479 h h11 h3 t h5 h1 h17
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h22 : ¬ p false 3 5 := fun t => c72 h _x4 _x2 h0 _x8 t h20
  have h23 : ¬ p false 0 5 := fun t => c82 h t _x2 h15 _x8 _x9 h20
  exact c16193 h h23 _x2 _x9 h21 h14 h15 h22 h16 _x10 _x8 _x15 _x14 _x4
theorem c16881 (_x18 : p false 3 6) (_x27 : p true 0 6) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 3 5 := fun t => c102 h _x4 _x2 _x14 t _x8 _x9
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 2 3 := fun t => c291 h _x27 h1 _x31 h3 t _x36
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 _x14
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : ¬ p false 5 6 := fun t => c774 h _x9 h0 _x14 t _x18 _x16
  have h10 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h11 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 h0 t _x18 _x16
  have h12 : ¬ p true 3 4 := fun t => c16800 h h5 _x18 _x2 t _x9 _x8 h3 _x14 _x4 h1
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h16 : ¬ p true 2 4 := fun t => c415 h h8 h1 _x31 h13 _x36 t
  have h17 : ¬ p true 2 5 := fun t => c409 h h8 h1 _x31 t _x36 h14
  have h18 : ¬ p true 0 2 := fun t => c16626 h _x36 t _x18 h14 _x27 h3 _x8 _x31 _x14 _x4 h1
  have h19 : ¬ p true 1 2 := fun t => c489 h h7 h8 h14 _x36 t _x31
  have h20 : ¬ p true 3 6 := fun t => c529 h h8 h1 _x31 h3 t h14
  have h21 : ¬ p true 0 3 := fun t => c573 h h8 t h3 _x31 h15 h14
  exact c1460 h h18 h19 h16 h17 h21 _x29 h12 h20
theorem c16882 (_x27 : p true 0 6) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c102 h _x4 _x2 _x14 t _x8 _x9
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 _x14
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 2 3 := fun t => c291 h _x27 h6 _x31 h2 t _x36
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c16881 h t _x27 _x14 _x2 _x29 _x16 _x9 _x31 _x36 _x4 _x8 _x1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c529 h h5 h6 _x31 h2 h10 t
  have h12 : ¬ p true 2 4 := fun t => c713 h h4 h5 t _x36 h10 h2
  have h13 : ¬ p true 1 4 := fun t => c591 h _x27 h5 t _x31 h2 h10
  have h14 : ¬ p true 0 2 := fun t => c293 h t h6 _x31 h2 h10 _x36
  have h15 : ¬ p true 1 2 := fun t => c271 h h4 h6 t _x36 h10 h2
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h18 : ¬ p false 5 6 := fun t => c776 h _x8 h0 _x14 t h16 _x16
  have h19 : ¬ p false 1 6 := fun t => c204 h _x4 _x2 h8 _x8 t h16
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : ¬ p false 0 3 := fun t => c4563 h h0 h1 _x14 h19 h9 h16 _x8 h17 h3 _x4 t
  have h23 : ¬ p true 3 4 := fun t => c547 h h5 h6 h21 h20 h2 t
  have h24 : ¬ p true 4 5 := fun t => c541 h h5 h6 h21 h10 h2 t
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c1507 h h14 h15 h7 t h13 h23 h24 h11)
  exact c289 h h25 h6 _x31 h26 _x36 h10
theorem c16883 (_x2 : p false 0 2) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16880 h t _x2 _x16 _x9 _x10 _x15 _x4 _x8 _x1)
  have h6 : ¬ p false 3 5 := fun t => c102 h _x4 _x2 h5 t _x8 _x9
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 6 := fun t => c16882 h t h5 _x2 _x29 _x16 _x9 h1 h2 _x4 _x8 _x1
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c190 h h9 _x2 h0 _x8 _x16 t
  have h11 : ¬ p false 3 6 := fun t => c194 h h9 _x2 h0 _x9 _x16 t
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  exact c529 h h3 h4 h1 h7 h13 h12
theorem c16884 (_x40 : p true 4 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 4 6 := fun t => c409 h h2 h1 h0 h3 _x36 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 1 6 := fun t => c421 h h2 h1 t _x36 h3 _x40
  have h7 : ¬ p true 2 4 := fun t => c411 h _x27 h1 h0 _x40 t _x36
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  exact c16387 h h9 _x18 _x17 h8 h5 _x10 _x8 _x14 _x4 _x1
theorem c16885 (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c293 h _x23 _x22 _x31 t _x39 _x36
  have h1 : ¬ p true 2 3 := fun t => c329 h _x26 _x23 t _x39 _x32 _x31
  have h2 : ¬ p true 0 3 := fun t => c289 h t _x22 _x31 _x35 _x36 _x39
  exact c1657 h h2 _x29 h1 h0 _x30 _x34 _x40 _x41
theorem c16886 (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x22 : p true 0 1) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1637 h _x29 t _x38 _x39 _x30 _x34 _x40 _x41)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1647 h t _x29 _x38 _x39 _x30 _x34 _x40 _x41)
  exact c295 h h1 _x22 _x31 _x42 _x36 h0
theorem c16887 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : ¬ p true 1 4 := fun t => c471 h _x27 h1 t _x31 _x35 _x36
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 4 6 := fun t => c409 h h1 h3 _x31 _x35 _x36 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c764 h _x8 h0 _x13 h5 t _x17
  have h7 : ¬ p false 1 6 := fun t => c246 h _x4 _x3 _x18 t h0 _x13
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : ¬ p true 2 4 := fun t => c415 h h1 h3 _x31 h8 _x36 t
  have h11 : ¬ p true 3 6 := fun t => c16885 h t h10 h9 _x26 _x40 h2 h4 _x35 _x23 _x29 _x31 _x36 h3
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c16886 h t h11 h10 h8 _x40 h2 h4 _x29 _x31 _x36 h3)
  have h13 : ¬ p true 0 3 := fun t => c341 h t _x23 _x36 h9 _x31 h12
  have h14 : ¬ p true 2 3 := fun t => c327 h _x27 _x23 t h12 _x31 h9
  exact c1652 h h13 _x29 h14 h11 h2 h10 _x40 h4
theorem c16888 (_x3 : p false 0 3) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x9 : p false 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 4 := fun t => c16887 h t _x3 _x26 _x40 _x17 _x18 _x27 _x35 _x23 _x29 _x31 _x36 _x4 _x8 _x1
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c481 h _x26 h0 h3 _x36 t _x31
  have h5 : ¬ p true 5 6 := fun t => c415 h h0 h1 _x31 t _x36 h3
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  exact c576 h _x4 _x3 _x17 h7 h6 _x9
theorem c16889 (_x13 : p false 2 4) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x30 : ¬ p true 1 4) (_x14 : ¬ p false 2 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 3 6 := fun t => c289 h _x24 h1 h2 h3 _x36 t
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : ¬ p true 4 6 := fun t => c409 h h5 h1 h2 h3 _x36 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c764 h _x8 h0 _x13 h7 t _x17
  have h9 : ¬ p false 1 6 := fun t => c16387 h _x13 _x18 _x17 t h7 _x10 _x8 _x14 _x4 _x1
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 2 4 := fun t => c415 h h5 h1 h2 h10 _x36 t
  have h13 : ¬ p true 3 5 := fun t => c341 h _x24 _x23 _x36 h11 h2 t
  exact c16886 h h13 h4 h12 h10 _x40 _x30 h6 _x29 h2 _x36 h1
theorem c16890 (_x5 : ¬ p false 0 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p true 4 5 := fun t => c16884 h t _x17 _x18 h2 _x14 _x10 h1 _x4 _x8 _x1
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 1 4 := fun t => c471 h h2 h5 t h6 h7 h1
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 4 6 := fun t => c409 h h5 h9 h6 h7 h1 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h13 : ¬ p false 0 3 := fun t => c16888 h t h12 h3 _x17 _x18 h2 h7 _x23 _x29 _x9 h6 h1 _x4 _x8 _x1
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p false 2 4 := fun t => c16889 h t h14 h3 _x17 _x18 h8 _x14 _x23 _x29 _x10 h1 _x4 _x8 _x1
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c922 h _x1 h13 _x5 _x6 t h15 _x14 _x15)
  have h18 : ¬ p true 1 6 := fun t => c481 h h12 h5 h16 h1 t h6
  have h19 : ¬ p false 1 6 := fun t => c746 h t h0 h17 _x17 h4 h11
  exact c11 h h19 h18
theorem c16891 (_x17 : p false 3 5) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 4 6 := fun t => c409 h h5 h3 h2 h6 h4 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c16890 h t _x17 _x18 _x6 _x14 _x23 _x29 _x9 _x10 _x15 _x4 _x8 _x1)
  have h10 : ¬ p false 2 4 := fun t => c134 h h9 _x4 t h0 _x8 _x17
  have h11 : ¬ p false 1 6 := fun t => c606 h h9 _x4 h8 t _x8 _x17
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  exact c479 h h1 h5 h12 h6 h2 h13
theorem c16892 (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 1 4 := fun t => c471 h _x27 _x25 t _x31 _x35 _x36
  have h1 : ¬ p true 4 5 := fun t => c461 h _x25 _x23 _x36 _x32 _x31 t
  have h2 : ¬ p true 2 4 := fun t => c479 h _x27 _x25 t _x35 _x31 _x32
  have h3 : ¬ p true 0 3 := fun t => c341 h t _x23 _x36 _x32 _x31 _x38
  exact c1652 h h3 _x29 _x33 _x39 h0 h2 h1 _x41
theorem c16893 (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 4 6 := fun t => c409 h h3 h2 h1 h4 _x36 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 3 6 := fun t => c293 h h7 h2 h1 h8 t _x36
  have h10 : ¬ p true 2 3 := fun t => c291 h _x27 h2 h1 h8 t _x36
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p true 1 6 := fun t => c16892 h t h10 h9 h8 _x27 h5 h4 h7 _x29 h1 _x36 h3
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c236 h _x4 t h11 h0 h13 h6
  have h15 : ¬ p false 2 4 := fun t => c16375 h h11 t _x17 h13 _x2 h14 _x10 _x8 _x14 _x4 _x1
  have h16 : ¬ p true 2 4 := fun t => c16233 h _x27 _x2 t _x17 h13 _x10 _x36 _x14 _x4 _x1
  exact c13 h h15 h16
theorem c16894 (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x29 : ¬ p true 1 3) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 4 6 := fun t => c409 h h4 h2 h1 h5 h3 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p true 1 4 := fun t => c471 h h9 h4 t h1 h5 h3
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c16893 h t h9 _x14 _x2 _x29 _x10 h3 _x4 _x8 _x1)
  have h12 : ¬ p false 3 6 := fun t => c16891 h h11 t _x6 _x14 h8 _x29 _x9 _x10 _x15 _x4 _x8 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c289 h t h2 h1 h5 h3 h13
  have h15 : ¬ p true 2 3 := fun t => c287 h h9 h2 h1 h5 t h13
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : ¬ p false 1 6 := fun t => c236 h _x4 h16 h17 h0 t h7
  have h19 : ¬ p false 0 5 := fun t => c130 h t _x4 _x9 h0 h17 h11
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h22 : ¬ p true 4 5 := fun t => c461 h h4 h8 h3 h20 h1 t
  have h23 : ¬ p true 2 4 := fun t => c479 h h9 h4 t h5 h1 h20
  exact c16885 h h13 h23 h20 h21 h22 h10 h6 h5 h8 _x29 h1 h3 h2
theorem c16895 (_x18 : p false 3 6) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 2 3 := fun t => c250 h _x6 _x4 _x9 h0 t _x18
  have h4 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t h0 _x8 _x18
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h7 : ¬ p true 3 5 := fun t => c63 h h1 h2 _x31 t h5 h6
  have h8 : ¬ p true 5 6 := fun t => c415 h h1 h2 _x31 t _x36 h6
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  exact c586 h _x6 _x4 _x9 _x8 h9 h10
theorem c16896 (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x29 : ¬ p true 1 3) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 4 6 := fun t => c409 h h4 h5 h2 h6 h3 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c16894 h t _x14 _x2 _x29 _x9 _x10 _x15 _x4 _x8 _x1)
  have h10 : ¬ p false 3 6 := fun t => c16895 h t h9 _x9 h2 h3 _x4 _x8 _x1
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c293 h h1 h5 h2 t h11 h3
  have h13 : ¬ p true 0 3 := fun t => c289 h t h5 h2 h6 h3 h11
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 0 5 := fun t => c614 h h9 t h14 _x8 _x9 h8
  have h17 : ¬ p false 5 6 := fun t => c586 h h9 _x4 _x9 _x8 h14 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c16203 h h8 h11 _x2 h14 h9 t _x10 _x8 _x15 _x14 _x4 _x1)
  have h19 : ¬ p false 2 4 := fun t => c226 h h9 h15 _x8 h0 t h8
  have h20 : ¬ p false 2 3 := fun t => c234 h h9 h15 t h0 _x9 h8
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c1519 h _x2 h20 h19 _x15 h16 _x10 t h17)
  exact c574 h h9 h15 h14 h21 _x9 h18
theorem c16897 (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x31 : p true 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p true 2 4 := fun t => c415 h h2 h3 _x31 h4 h1 t
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c16527 h _x18 t _x27 h1 _x17 _x8 _x31 _x14 _x4 h3
  have h8 : ¬ p false 0 3 := fun t => c128 h _x4 t _x17 _x14 h0 _x9
  have h9 : ¬ p false 1 6 := fun t => c830 h t _x9 h6 _x14 _x17 _x18
  exact c1129 h _x1 _x2 h8 _x5 h9 _x15 h7 _x21
theorem c16898 (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 0 2 := fun t => c16883 h t _x29 _x16 _x9 _x10 _x15 _x4 _x8 _x1
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16896 h t h2 _x29 _x9 _x10 _x15 _x4 _x8 _x1)
  have h4 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h3
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 5 6 := fun t => c774 h _x9 h0 h3 t _x18 _x16
  have h11 : ¬ p false 3 5 := fun t => c16897 h t h10 _x18 h1 h4 h3 h2 _x9 h6 _x15 _x4 _x8 _x1
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c291 h h1 h9 h6 h12 t h7
  have h14 : ¬ p true 4 6 := fun t => c16626 h h7 h5 _x18 t h1 h12 _x8 h6 h3 _x4 h9
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h17 : ¬ p false 4 5 := fun t => c772 h _x8 h0 h3 t h16 _x18
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c1078 h _x1 h2 t _x6 _x10 h11 h17 h10)
  have h20 : ¬ p true 1 6 := fun t => c461 h h8 h5 h7 t h6 h18
  have h21 : ¬ p false 1 6 := fun t => c236 h _x4 h19 h15 h0 t h16
  exact c11 h h21 h20
theorem c16899 (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c776 h _x8 h0 _x14 t _x20 _x16
  have h2 : ¬ p false 1 6 := fun t => c766 h t h0 _x14 _x17 _x16 _x20
  exact c1130 h _x1 _x2 _x3 _x5 h2 _x15 _x18 h1
theorem c16900 (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c16883 h t _x29 _x16 _x9 _x10 _x15 _x4 _x8 _x1
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16896 h t h1 _x29 _x9 _x10 _x15 _x4 _x8 _x1)
  have h3 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h2
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p false 3 6 := fun t => c16898 h t _x6 _x29 _x16 _x9 _x10 _x15 _x4 _x8 _x1
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c293 h h5 h8 h6 t h11 h7
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c128 h _x4 t h13 h2 h0 _x9
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p false 4 6 := fun t => c16899 h t h14 h13 h10 h3 h2 h1 _x16 _x15 _x8 _x1
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c1127 h _x1 h1 h14 h3 _x15 h10 h16 t)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1131 h _x1 h1 h14 h3 t _x15 h10 h16)
  exact c16734 h _x16 h19 h5 h18 h15 _x9 h4 h11 h17 _x29 h13 h9 h2 h8
theorem c16901 (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 2 := fun t => c16883 h t _x29 _x16 _x9 _x10 _x15 _x4 _x8 _x1
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16896 h t h5 _x29 _x9 _x10 _x15 _x4 _x8 _x1)
  have h8 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h7
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c16900 h t _x29 _x16 _x9 _x10 _x15 _x4 _x8 _x1)
  have h10 : ¬ p false 5 6 := fun t => c466 h h9 _x4 _x9 h0 h7 t
  have h11 : ¬ p false 3 6 := fun t => c16895 h t h9 _x9 h1 h2 _x4 _x8 _x1
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : ¬ p true 2 4 := fun t => c415 h h3 h4 h1 h12 h2 t
  have h15 : ¬ p true 3 5 := fun t => c293 h h6 h4 h1 t h13 h2
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h18 : ¬ p false 4 6 := fun t => c14581 h h17 h16 h7 _x15 t h9 _x4 _x9 _x8
  have h19 : ¬ p false 0 3 := fun t => c128 h _x4 t h17 h7 h0 _x9
  exact c1127 h _x1 h5 h19 h8 _x15 h11 h18 h10
theorem c16902 (_x16 : p false 3 4) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c16901 h t _x16 _x9 _x10 _x15 _x4 _x8 _x1)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c138 h h7 _x4 _x16 _x8 h0 t
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c16352 h t _x10 h5 _x15 h8 _x4 _x1
  have h11 : ¬ p true 4 6 := fun t => c409 h h3 h4 h1 h9 h2 t
  exact c20 h h10 h11
theorem c16903 (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c16902 h t _x9 _x10 _x15 _x4 _x8 _x1
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 4 6 := fun t => c409 h h5 h6 h3 h7 h4 t
  have h9 : ¬ p true 2 3 := fun t => c59 h h5 h6 h3 h7 t h2
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : ¬ p true 1 3 := fun t => c16352 h h10 _x10 t _x15 _x14 _x4 _x1
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c16896 h _x14 t h12 _x9 _x10 _x15 _x4 _x8 _x1)
  have h14 : ¬ p false 3 6 := fun t => c192 h _x4 h13 h0 _x8 t h10
  have h15 : ¬ p false 0 6 := fun t => c202 h t h13 h11 _x8 _x9 h10
  have h16 : ¬ p false 1 6 := fun t => c204 h _x4 h13 h11 _x8 t h10
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h20 : ¬ p true 0 3 := fun t => c289 h t h6 h3 h7 h4 h17
  have h21 : ¬ p true 1 4 := fun t => c841 h h3 t h2 h17 h4 h7
  have h22 : ¬ p true 4 5 := fun t => c531 h h18 h6 h3 t h2 h17
  have h23 : ¬ p true 3 5 := fun t => c719 h h18 h5 h2 t h7 h4
  have h24 : ¬ p true 2 4 := fun t => c479 h h18 h5 t h7 h3 h19
  exact c1657 h h20 h12 h9 h23 h21 h24 h22 h8
theorem c16904 (_x27 : p true 0 6) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 4 6 := fun t => c527 h _x27 h1 _x31 _x38 _x37 t
  have h3 : ¬ p true 2 3 := fun t => c291 h _x27 h1 _x31 _x38 t _x36
  have h4 : ¬ p true 1 6 := fun t => c599 h _x27 h0 _x37 _x38 _x31 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  exact c204 h _x4 _x2 h6 _x8 h7 h5
theorem c16905 (_x6 : p false 0 6) (_x14 : p false 2 5) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 h0 _x14 t
  have h4 : ¬ p false 3 6 := fun t => c16895 h t _x6 _x9 _x31 _x36 _x4 _x8 _x1
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  exact c535 h h1 h2 _x31 h5 h6 _x37
theorem c16906 (_x2 : p false 0 2) (_x14 : p false 2 5) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c16905 h t _x14 _x37 _x9 _x31 _x36 _x4 _x8 _x1
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p false 3 5 := fun t => c102 h _x4 _x2 _x14 t _x8 _x9
  have h3 : ¬ p true 3 5 := fun t => c16904 h h1 t _x2 _x37 _x31 _x36 _x4 _x8 _x1
  exact c17 h h2 h3
theorem c16907 (_x17 : p false 3 5) (_x18 : p false 3 6) (_x29 : ¬ p true 1 3) (_x14 : p false 2 5) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c16906 h t _x14 _x37 _x9 _x31 _x36 _x4 _x8 _x1
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p false 0 6 := fun t => c16905 h t _x14 _x37 _x9 _x31 _x36 _x4 _x8 _x1
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 4 6 := fun t => c16527 h _x18 t h4 _x36 _x17 _x8 _x31 _x14 _x4 h6
  have h8 : ¬ p false 0 3 := fun t => c128 h _x4 t _x17 _x14 h0 _x9
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : ¬ p true 2 5 := fun t => c409 h h5 h6 _x31 t _x36 h9
  have h12 : ¬ p true 3 5 := fun t => c16626 h _x36 h2 _x18 h9 h4 t _x8 _x31 _x14 _x4 h6
  have h13 : ¬ p true 4 5 := fun t => c413 h h2 h6 _x31 t h9 _x36
  have h14 : ¬ p true 5 6 := fun t => c537 h h10 h6 _x31 t h9 _x37
  have h15 : ¬ p true 1 2 := fun t => c153 h h10 h6 t _x36 h9 _x37
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h18 : ¬ p false 2 4 := fun t => c824 h _x9 _x8 _x18 h17 _x14 t
  have h19 : ¬ p false 0 5 := fun t => c588 h t _x4 _x9 _x8 _x18 h17
  have h20 : ¬ p false 2 3 := fun t => c752 h _x9 h0 t _x18 h17 h16
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h24 : ¬ p true 1 4 := fun t => c493 h h4 h22 _x31 t h21 _x36
  exact c16735 h h23 h12 h13 h24 h11 h15 _x37 h2 h22 h9 _x29 h6
theorem c16908 (_x38 : p true 3 5) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 4 6 := fun t => c527 h _x27 h1 _x31 _x38 _x37 t
  have h3 : ¬ p true 2 5 := fun t => c719 h _x27 h0 _x37 _x38 t _x36
  have h4 : ¬ p true 2 3 := fun t => c291 h _x27 h1 _x31 _x38 t _x36
  have h5 : ¬ p true 1 6 := fun t => c599 h _x27 h0 _x37 _x38 _x31 t
  have h6 : ¬ p true 3 6 := fun t => c293 h _x23 h1 _x31 _x38 t _x36
  have h7 : ¬ p true 5 6 := fun t => c667 h h0 _x23 _x36 t _x38 _x37
  have h8 : ¬ p true 1 2 := fun t => c79 h h0 _x23 t _x31 _x38 _x37
  have h9 : ¬ p true 2 4 := fun t => c65 h _x23 h1 _x31 _x38 _x37 t
  exact c1587 h h8 h4 h9 h3 h5 h6 h2 h7
theorem c16909 (_x29 : ¬ p true 1 3) (_x14 : p false 2 5) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c16905 h t _x14 _x37 _x9 _x31 _x36 _x4 _x8 _x1
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : ¬ p false 0 2 := fun t => c16906 h t _x14 _x37 _x9 _x31 _x36 _x4 _x8 _x1
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c16908 h t h4 h2 _x37 _x31 _x36 _x1
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c128 h _x4 t h6 _x14 h0 _x9
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 3 6 := fun t => c16907 h h6 t _x29 _x14 _x37 _x9 _x31 _x36 _x4 _x8 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c289 h h8 h10 _x31 t _x36 h12
  have h14 : ¬ p true 1 2 := fun t => c151 h h9 h10 t _x36 h12 _x37
  have h15 : ¬ p true 5 6 := fun t => c535 h h9 h10 _x31 t h12 _x37
  have h16 : ¬ p true 4 5 := fun t => c531 h h2 h10 _x31 t _x37 h12
  have h17 : ¬ p true 1 4 := fun t => c173 h h4 h10 t _x37 h12 _x36
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c1337 h h14 _x29 h17 t h13 h5 h16 h15)
  have h19 : ¬ p true 2 4 := fun t => c185 h h4 h10 h18 h12 _x37 t
  have h20 : ¬ p true 0 5 := fun t => c601 h t h9 _x37 h12 h18 _x31
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  exact c134 h h22 _x4 h21 h0 _x8 h6
theorem c16910 (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 3 4 := fun t => c16902 h t _x9 _x10 _x15 _x4 _x8 _x1
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16903 h t _x9 _x10 _x15 _x4 _x8 _x1)
  have h6 : ¬ p false 0 6 := fun t => c16905 h t h5 h4 _x9 h0 h1 _x4 _x8 _x1
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p false 0 2 := fun t => c16906 h t h5 h4 _x9 h0 h1 _x4 _x8 _x1
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c16908 h t h9 h7 h4 h0 h1 _x1
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c16909 h t h5 h4 _x9 h0 h1 _x4 _x8 _x1)
  exact c16760 h _x8 h1 h12 h11 h7 h5 _x4 h2
theorem c16911 (_x17 : p false 3 5) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 1 4 := fun t => c16910 h t _x10 _x15 _x4 _x8 _x1
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 0 6 := fun t => c471 h t h4 h3 h1 h6 h5
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 4 6 := fun t => c409 h h4 h9 h1 h6 h5 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c190 h h8 t h0 _x8 _x16 h11
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c465 h h4 h13 h5 t h1 h3
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p true 1 3 := fun t => c16352 h h11 _x10 t _x15 _x14 _x4 _x1
  have h17 : ¬ p false 2 4 := fun t => c764 h _x8 h0 t h11 h15 _x17
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1168 h _x1 h2 _x10 t h12 h17 _x14 _x15)
  have h20 : ¬ p false 0 5 := fun t => c606 h t _x4 h11 h19 _x8 _x17
  have h21 : ¬ p false 4 5 := fun t => c604 h h8 _x4 t _x17 _x8 h19
  have h22 : ¬ p false 2 3 := fun t => c260 h h8 _x4 _x16 t h0 h19
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h26 : ¬ p true 1 6 := fun t => c419 h h23 h9 t h5 h18 h24
  have h27 : ¬ p true 0 3 := fun t => c16224 h t h18 h24 h8 h19 h1 h6 _x4 h9
  have h28 : ¬ p true 3 4 := fun t => c59 h h4 h9 h1 h6 h25 t
  have h29 : ¬ p true 3 5 := fun t => c63 h h4 h9 h1 t h25 h18
  exact c1749 h h27 h16 h28 h29 h7 h26 h10 h14
theorem c16912 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 1 4 := fun t => c16910 h t _x10 _x15 _x4 _x8 _x1
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 0 6 := fun t => c471 h t h1 h4 h2 h6 h5
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 4 6 := fun t => c409 h h1 h9 h2 h6 h5 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c190 h h8 t h0 _x8 _x16 h11
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p false 3 5 := fun t => c16911 h t _x16 _x14 _x10 _x15 _x4 _x8 _x1
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c293 h h13 h9 h2 h15 t h5
  have h17 : ¬ p true 2 3 := fun t => c89 h h1 h13 t h15 h2 h4
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : ¬ p false 2 4 := fun t => c254 h h8 _x4 t h0 _x8 h18
  have h21 : ¬ p false 1 6 := fun t => c260 h h8 _x4 _x16 h19 h0 t
  exact c1168 h _x1 h3 _x10 h21 h12 h20 _x14 _x15
theorem c16913 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c16910 h t _x10 _x15 _x4 _x8 _x1
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 4 6 := fun t => c409 h h5 h6 h3 h7 h4 t
  have h9 : ¬ p true 0 6 := fun t => c471 h t h5 h2 h3 h7 h4
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : ¬ p false 3 4 := fun t => c16912 h t _x14 _x10 _x15 _x4 _x8 _x1
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c59 h h5 h6 h3 h7 t h13
  have h15 : ¬ p true 3 6 := fun t => c841 h h3 h2 h13 t h4 h7
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : ¬ p false 2 4 := fun t => c254 h h11 _x4 t h0 _x8 h17
  have h19 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 _x8 h17 h10
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1168 h _x1 h1 _x10 t h19 h18 _x14 _x15)
  have h22 : ¬ p true 0 3 := fun t => c61 h t h6 h3 h7 h20 h13
  have h23 : ¬ p false 0 3 := fun t => c236 h _x4 t h16 h0 h21 h10
  exact c3 h h23 h22
theorem c16914 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 h0 _x8 _x17 t
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p true 1 2 := fun t => c483 h _x27 h1 h3 _x31 t _x36
  have h5 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 _x14
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c493 h _x27 h6 _x31 _x30 t _x36
  have h8 : ¬ p true 2 5 := fun t => c471 h _x27 h1 _x30 _x31 t _x36
  have h9 : ¬ p true 1 3 := fun t => c10284 h h6 t
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h12 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 _x14 t _x18 _x16
  have h13 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 h0 t _x18 _x16
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : ¬ p true 0 2 := fun t => c413 h t h10 _x31 h3 h14 _x36
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16535 h h3 t _x18 h14 h8 _x27 _x36 _x17 h9 _x31 _x14 _x4 h10)
  have h19 : ¬ p true 0 3 := fun t => c563 h _x27 t h18 _x30 _x31 h15
  have h20 : ¬ p true 3 6 := fun t => c535 h h1 h10 _x31 h15 t h18
  have h21 : ¬ p true 3 5 := fun t => c599 h _x27 h1 h18 t _x31 h16
  exact c1459 h h17 h4 h7 h8 h19 h9 h21 h20
theorem c16915 (_x17 : p false 3 5) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 _x14
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c493 h _x27 h2 _x31 _x30 t _x36
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : ¬ p true 2 5 := fun t => c471 h _x27 h5 _x30 _x31 t _x36
  have h7 : ¬ p true 1 3 := fun t => c10284 h h2 t
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 h0 _x8 _x17 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p false 3 6 := fun t => c16914 h t _x17 _x27 _x2 _x16 _x14 _x30 _x31 _x36 _x4 _x8 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c531 h _x27 h8 _x31 h10 t h12
  have h14 : ¬ p true 4 6 := fun t => c16540 h h10 h13 h12 t h6 _x27 _x36 _x17 h7 _x31 _x14 _x4 h8
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c776 h _x8 h0 _x14 t h15 _x16
  have h17 : ¬ p false 1 6 := fun t => c810 h t _x8 _x17 _x14 h4 h15
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  exact c16529 h h10 _x30 h19 h18 h2 h13 h12 h6 _x27 _x36 h7 _x31 h8
theorem c16916 (_x27 : p true 0 6) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 _x14
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c10284 h h2 t
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : ¬ p true 2 5 := fun t => c471 h _x27 h4 _x30 _x31 t _x36
  have h6 : ¬ p true 2 4 := fun t => c493 h _x27 h2 _x31 _x30 t _x36
  have h7 : ¬ p false 3 5 := fun t => c16915 h t _x27 _x2 _x16 _x14 _x30 _x31 _x36 _x4 _x8 _x1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 3 4 := fun t => c16904 h _x27 h8 _x2 t _x31 _x36 _x4 _x8 _x1
  have h10 : ¬ p true 3 6 := fun t => c591 h _x27 h4 _x30 _x31 h8 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 h11 t
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c463 h h2 t _x36 h13 _x30 _x31
  have h15 : ¬ p true 1 2 := fun t => c489 h h2 h4 h13 _x36 t _x31
  have h16 : ¬ p true 0 3 := fun t => c571 h _x27 t h8 _x31 _x30 h13
  exact c1460 h h14 h15 h6 h5 h16 h3 h9 h10
theorem c16917 (_x17 : p false 3 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 h0 _x8 _x16 t
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 _x14
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h6 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 h0 _x8 _x17 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c16550 h h7 h2 t _x6 _x15 _x17 h5 _x31 _x14 _x4 _x22)
  exact c16646 h _x16 h7 _x2 h4 h8 _x6 _x8 _x4 _x22
theorem c16918 (_x2 : p false 0 2) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16913 h t _x10 _x15 _x4 _x8 _x1)
  have h2 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h1
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p false 1 4 := fun t => c16910 h t _x10 _x15 _x4 _x8 _x1
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 0 6 := fun t => c16916 h t _x2 _x16 h1 h5 h6 h7 _x4 _x8 _x1
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c190 h h11 _x2 h0 _x8 _x16 t
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p false 3 5 := fun t => c16917 h t h11 _x2 _x16 h1 h6 _x15 _x4 _x8 h9
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c529 h h8 h9 h6 h15 t h13
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c650 h h11 _x2 h1 t _x16 h17
  have h19 : ¬ p true 4 5 := fun t => c16646 h _x16 t _x2 h3 h17 h11 _x8 _x4 h9
  exact c19 h h18 h19
theorem c16919 (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16913 h t _x10 _x15 _x4 _x8 _x1)
  have h2 : ¬ p false 1 4 := fun t => c16910 h t _x10 _x15 _x4 _x8 _x1
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h1
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 0 2 := fun t => c16918 h t _x16 _x10 _x15 _x4 _x8 _x1
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c465 h h6 h10 h5 t h4 h3
  have h12 : ¬ p true 4 6 := fun t => c463 h h8 h10 h5 t h3 h4
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  exact c776 h _x8 h0 h1 h13 h14 _x16
theorem c16920 (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 2 5 := fun t => c471 h h5 h3 h2 _x31 t _x36
  have h7 : ¬ p true 3 5 := fun t => c16904 h h5 t _x2 h1 _x31 _x36 _x4 _x8 _x1
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p true 1 3 := fun t => c16760 h _x8 _x36 t h8 h5 _x14 _x4 h4
  have h10 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 h0 _x8 h8 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c483 h h5 h3 h11 _x31 t _x36
  have h13 : ¬ p true 2 4 := fun t => c411 h h5 h4 _x31 h11 t _x36
  have h14 : ¬ p true 3 6 := fun t => c531 h h5 h4 _x31 h11 h1 t
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : ¬ p false 0 5 := fun t => c134 h t _x4 h15 h0 _x8 h8
  have h18 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 h16 t
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c1018 h _x1 t h17 _x6 _x9 _x16 h10 h18)
  have h22 : ¬ p true 0 2 := fun t => c463 h h19 t _x36 h20 h2 _x31
  have h23 : ¬ p false 1 6 := fun t => c246 h _x4 h21 h16 t h0 h15
  have h24 : ¬ p false 5 6 := fun t => c704 h _x4 h21 h16 t _x14 h15
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c1459 h h22 h12 h13 h6 t h9 h7 h14)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  exact c565 h h19 h25 h1 h2 h26 h27
theorem c16921 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 1 4 := fun t => c16910 h t _x10 _x15 _x4 _x8 _x1
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16913 h t _x10 _x15 _x4 _x8 _x1)
  have h5 : ¬ p false 3 4 := fun t => c16919 h t _x10 _x15 _x4 _x8 _x1
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c16920 h t _x2 h5 h4 h3 h2 h1 _x4 _x8 _x1)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c16868 h _x17 t _x2 h5 _x15 h3 _x8 h6 h4 _x4 h8)
  have h10 : ¬ p false 5 6 := fun t => c310 h h6 _x2 h0 _x8 _x17 t
  have h11 : ¬ p false 2 4 := fun t => c254 h h6 _x4 t h0 _x8 h9
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  exact c415 h h7 h8 h2 h12 h1 h13
theorem c16922 (_x18 : p false 3 6) (_x38 : p true 3 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c16904 h t _x38 _x2 _x37 _x31 _x36 _x4 _x8 _x1
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 0 5 := fun t => c374 h _x6 t _x14 h0 _x8 _x18
  have h5 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t h0 _x8 _x18
  have h6 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h10 : ¬ p true 5 6 := fun t => c415 h h2 h3 _x31 t _x36 h8
  have h11 : ¬ p true 0 2 := fun t => c65 h t h3 _x31 _x38 _x37 h8
  have h12 : ¬ p true 1 6 := fun t => c481 h h7 h2 h8 _x36 t _x31
  have h13 : ¬ p true 2 3 := fun t => c47 h h7 h3 _x30 h8 t _x38
  have h14 : ¬ p true 3 6 := fun t => c833 h _x31 _x30 h8 _x36 t _x38
  have h15 : ¬ p true 1 2 := fun t => c27 h h7 h3 t h8 _x37 _x38
  have h16 : ¬ p true 2 5 := fun t => c409 h h2 h3 _x31 t _x36 h9
  exact c1605 h h11 h15 h13 h16 h1 h12 h14 h10
theorem c16923 (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c16919 h t _x10 _x15 _x4 _x8 _x1
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16913 h t _x10 _x15 _x4 _x8 _x1)
  have h4 : ¬ p false 1 4 := fun t => c16910 h t _x10 _x15 _x4 _x8 _x1
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c16920 h t _x2 h1 h3 h4 h6 h7 _x4 _x8 _x1)
  have h11 : ¬ p false 3 5 := fun t => c16921 h t _x2 _x10 _x15 _x4 _x8 _x1
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c16904 h t h12 _x2 h2 h6 h7 _x4 _x8 _x1
  have h14 : ¬ p false 3 6 := fun t => c16922 h t h12 h10 _x2 h2 h3 h5 h6 h7 _x4 _x8 _x1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c151 h h8 h9 t h7 h15 h2
  have h17 : ¬ p true 2 5 := fun t => c841 h h6 h5 h2 h15 h7 t
  have h18 : ¬ p true 0 2 := fun t => c173 h t h9 h5 h2 h15 h7
  have h19 : ¬ p true 4 6 := fun t => c529 h h8 h9 h6 h12 h15 t
  have h20 : ¬ p true 2 4 := fun t => c833 h h6 h5 t h7 h15 h12
  have h21 : ¬ p true 5 6 := fun t => c535 h h8 h9 h6 t h15 h2
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h24 : ¬ p true 0 5 := fun t => c2765 h h13 h8 h19 h21 h2 h6 h18 h16 h17 h20 t
  have h25 : ¬ p false 0 3 := fun t => c226 h h10 t _x8 h0 h23 h22
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c1218 h _x1 h4 _x10 t h25 h1 h11 h14)
  exact c486 h h26 _x4 h22 h27 h0 h3
theorem c16924 (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 3 6 := fun t => c173 h h4 h2 h3 h1 t _x36
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p true 3 5 := fun t => c16908 h t h4 h7 h1 _x31 _x36 _x1
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c16527 h h6 t h7 _x36 h9 _x8 _x31 _x14 _x4 h2
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c463 h t h4 _x36 h11 h3 _x31
  have h13 : ¬ p true 4 5 := fun t => c413 h h4 h2 _x31 t h11 _x36
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h16 : ¬ p false 2 4 := fun t => c134 h h14 _x4 t h0 _x8 h9
  have h17 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 _x14 h15
  exact c1030 h _x1 _x2 h17 _x6 _x9 h16 _x16 h10
theorem c16925 (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p false 1 4 := fun t => c16910 h t _x10 _x15 _x4 _x8 _x1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16913 h t _x10 _x15 _x4 _x8 _x1)
  have h8 : ¬ p false 3 4 := fun t => c16919 h t _x10 _x15 _x4 _x8 _x1
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p false 0 2 := fun t => c16923 h t _x10 _x15 _x4 _x8 _x1
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c465 h h2 h11 h1 t h4 h6
  have h13 : ¬ p true 3 6 := fun t => c173 h h11 h3 h6 h9 t h1
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c16924 h t h10 h8 h7 h5 h4 h1 _x4 _x8 _x1)
  have h17 : ¬ p false 0 3 := fun t => c346 h h16 t _x8 h0 h7 h14
  have h18 : ¬ p false 0 5 := fun t => c374 h h16 t h7 h0 _x8 h15
  have h19 : ¬ p false 2 4 := fun t => c254 h h16 _x4 t h0 _x8 h15
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c1036 h _x1 h10 h17 h18 h5 h19 h8 t)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c1035 h _x1 h10 h17 h18 h5 h19 h8 t)
  exact c772 h _x8 h0 h7 h20 h21 h15
theorem c16926 (_x31 : p true 1 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h2 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 h0 h1 t _x16
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 4 6 := fun t => c409 h h6 h7 _x31 h4 h5 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c436 h _x4 _x2 h0 h1 t h9
  have h11 : ¬ p false 0 6 := fun t => c190 h t _x2 h0 _x8 _x16 h9
  have h12 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 h0 _x8 t h9
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h16 : ¬ p true 2 4 := fun t => c415 h h6 h7 _x31 h13 h5 t
  have h17 : ¬ p true 2 3 := fun t => c291 h h14 h7 _x31 h3 t h5
  have h18 : ¬ p true 0 3 := fun t => c289 h t h7 _x31 h4 h5 h15
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h22 : ¬ p false 0 5 := fun t => c94 h t _x2 h19 _x16 _x8 h1
  have h23 : ¬ p false 4 5 := fun t => c96 h h21 _x2 h19 t h1 _x8
  have h24 : ¬ p false 1 6 := fun t => c204 h _x4 _x2 h20 _x8 t h9
  exact c1871 h h22 _x14 h2 h23 h11 h24 _x15 h12
theorem c16927 (_x18 : p false 3 6) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h2 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 h0 h1 t _x16
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h8 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 h0 t _x18 _x16
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : ¬ p true 0 3 := fun t => c693 h h5 t h3 _x35 h4 h9
  have h12 : ¬ p true 4 5 := fun t => c421 h h5 h6 h10 h4 _x35 t
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  exact c80 h h13 _x2 h0 h1 h14 _x16
theorem c16928 (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c1871 h _x5 _x14 _x17 t _x6 _x11 _x15 _x18)
  have h6 : ¬ p true 0 3 := fun t => c301 h t _x22 h4 h3 h2 h1
  have h7 : ¬ p false 0 3 := fun t => c80 h t _x2 h0 _x10 h5 _x16
  exact c3 h h7 h6
theorem c16929 (_x20 : p false 4 6) (_x11 : p false 1 6) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x31 : ¬ p true 1 5) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : ¬ p true 2 4 := fun t => c711 h _x27 h0 t _x35 _x38 _x39
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 1 2 := fun t => c267 h _x27 h3 t _x35 _x38 _x39
  have h5 : ¬ p true 3 4 := fun t => c719 h _x27 h0 t _x38 _x35 _x36
  have h6 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t _x8 _x11 _x20
  have h7 : ¬ p true 1 6 := fun t => c16273 h t _x38 _x20 h2 _x11 _x8 _x36 _x35 _x4 h3
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : ¬ p true 4 6 := fun t => c729 h _x26 h0 t _x39 h8 _x35
  have h10 : ¬ p true 4 5 := fun t => c723 h _x27 h0 t _x35 h8 _x39
  exact c2440 h h7 _x31 h4 h9 h10 _x36 _x38 h5 h1 _x35 _x27
theorem c16930 (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 3 6 := fun t => c16927 h t _x2 _x16 h1 _x15 _x4 _x8 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 1 5 := fun t => c16926 h t _x2 _x16 _x14 _x15 _x4 _x8 _x1
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h6 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 h0 h5 t _x16
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p true 2 4 := fun t => c711 h h11 h9 t h1 h7 h3
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c94 h t _x2 h13 _x16 _x8 h5
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c16928 h t h14 _x6 h2 h6 _x2 _x16 _x14 h5 _x15 h10)
  have h17 : ¬ p false 4 6 := fun t => c16929 h t h16 h15 h11 h3 h4 h7 _x2 h1 h8 _x4 _x8 _x1
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c1868 h h14 _x14 h6 t _x6 _x15 h2 h17)
  have h20 : ¬ p true 0 3 := fun t => c693 h h9 t h7 h1 h8 h18
  have h21 : ¬ p false 0 3 := fun t => c80 h t _x2 h0 h5 h19 _x16
  exact c3 h h21 h20
theorem c16931 (_x2 : p false 0 2) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 h0 h2 t _x16
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c16926 h t _x2 _x16 _x14 _x15 _x4 _x8 _x1
  have h9 : ¬ p false 3 6 := fun t => c16927 h t _x2 _x16 h1 _x15 _x4 _x8 _x1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c16930 h t _x2 _x16 _x14 _x15 _x4 _x8 _x1)
  have h12 : ¬ p false 4 6 := fun t => c190 h h11 _x2 h0 _x8 _x16 t
  have h13 : ¬ p false 5 6 := fun t => c594 h h11 _x4 _x16 _x8 h2 t
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : ¬ p true 0 3 := fun t => c693 h h4 t h7 h1 h3 h14
  have h17 : ¬ p true 1 3 := fun t => c509 h h4 h5 t h7 h15 h14
  have h18 : ¬ p true 0 2 := fun t => c649 h h4 t h1 h7 h10 h14
  have h19 : ¬ p true 1 2 := fun t => c389 h h4 h5 t h1 h15 h14
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h21 : ¬ p false 4 5 := fun t => c80 h h20 _x2 h0 h2 t _x16
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h23 : ¬ p true 1 6 := fun t => c541 h h4 h5 t h10 h7 h22
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p false 2 3 := fun t => c260 h h11 _x4 _x16 t h0 h24
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h27 : ¬ p true 0 6 := fun t => c723 h t h4 h22 h1 h26 h10
  exact c3024 h h18 h23 h8 h27 h19 h17 h16 h10 h14 h1 h26
theorem c16932 (_x17 : p false 3 5) (_x31 : p true 1 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : ¬ p true 4 6 := fun t => c409 h h4 h2 _x31 h1 h3 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p false 2 4 := fun t => c762 h _x10 h0 t h6 _x18 _x17
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c479 h h7 h4 h9 h1 _x31 t
  have h11 : ¬ p true 4 5 := fun t => c411 h h7 h2 _x31 t h9 h3
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  exact c9127 h h8 _x16 h6 _x6 _x18 _x1 _x17 _x14 _x15 h12 _x10 h13
theorem c16933 (_x31 : p true 1 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 0 2 := fun t => c16931 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 4 6 := fun t => c409 h h7 h8 _x31 h4 h6 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c608 h t _x4 h10 _x18 _x8 h5
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c10284 h h12 t
  have h14 : ¬ p false 3 5 := fun t => c16932 h t _x31 _x6 _x18 _x16 _x14 h5 _x15 _x1
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c293 h h3 h8 _x31 h15 t h6
  have h17 : ¬ p true 2 3 := fun t => c291 h h1 h8 _x31 h15 t h6
  have h18 : ¬ p true 1 6 := fun t => c16892 h t h17 h16 h15 h1 h9 h4 h3 h13 _x31 h6 h7
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : ¬ p false 5 6 := fun t => c744 h h5 h0 h19 _x16 h10 t
  have h22 : ¬ p false 4 5 := fun t => c750 h h5 h0 h19 _x18 h10 t
  have h23 : ¬ p false 0 3 := fun t => c236 h _x4 t h19 h0 h20 h10
  exact c1077 h _x1 h2 h23 _x6 _x14 h14 h22 h21
theorem c16934 (_x32 : p true 1 6) (_x13 : ¬ p false 2 4) (_x5 : ¬ p false 0 5) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 4 5 := fun t => c421 h h5 h6 _x32 h4 h3 t
  have h8 : ¬ p true 1 4 := fun t => c473 h h2 h5 t _x32 h4 h3
  have h9 : ¬ p true 5 6 := fun t => c427 h h5 h6 _x32 t h3 h1
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h13 : ¬ p false 2 3 := fun t => c750 h _x10 h0 t _x18 _x20 h10
  have h14 : ¬ p false 0 3 := fun t => c584 h _x4 t _x18 h12 _x10 h11
  exact c922 h _x1 h14 _x5 _x6 h13 _x13 _x14 _x15
theorem c16935 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 0 5 := fun t => c608 h t _x4 _x20 _x18 _x8 h2
  have h5 : ¬ p false 2 4 := fun t => c762 h h2 h0 t _x20 _x18 _x17
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c16934 h t h5 h4 _x20 _x6 _x18 _x14 h2 _x15 _x4 _x1
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c9127 h h5 _x16 _x20 _x6 _x18 _x1 _x17 _x14 _x15 h8 h2 t
  have h10 : ¬ p false 0 3 := fun t => c572 h _x4 t _x17 h2 h8 _x20
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c922 h _x1 h10 h4 _x6 t h5 _x14 _x15)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c16295 h h11 h12 _x20 h7 h5 h1 h8 h2 t _x8 _x15 _x14 _x4 _x1)
  have h15 : ¬ p false 5 6 := fun t => c744 h h2 h0 h13 _x16 _x20 t
  have h16 : ¬ p true 5 6 := fun t => c383 h h1 h3 h14 h6 h11 t
  exact c21 h h15 h16
theorem c16936 (_x11 : ¬ p false 1 6) (_x41 : p true 4 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p false 2 4 := fun t => c16238 h t _x17 _x11 h1 _x8 _x15 _x35 _x4 _x1
  have h7 : ¬ p true 4 5 := fun t => c421 h h3 h4 h5 h2 _x35 t
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : ¬ p true 0 5 := fun t => c423 h t h4 h5 _x41 h8 _x35
  have h10 : ¬ p true 5 6 := fun t => c427 h h3 h4 h5 t _x35 h8
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : ¬ p false 2 3 := fun t => c140 h h11 _x4 _x16 t h0 h1
  have h14 : ¬ p false 1 4 := fun t => c588 h h11 _x4 t _x8 _x18 h12
  have h15 : ¬ p true 0 3 := fun t => c16248 h t h11 _x41 h8 h5 h1 h2 _x4 h4
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h18 : ¬ p true 1 3 := fun t => c257 h _x27 h3 h8 h16 t h5
  have h19 : ¬ p true 3 4 := fun t => c171 h _x27 h4 h17 t h16 h2
  exact c14455 h h7 h4 h18 _x35 _x41 h9 _x4 h11 h17 h15 h1 _x27 h19
theorem c16937 (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c16936 h t h2 _x17 _x27 _x18 _x16 _x35 _x15 _x4 _x8 _x1)
  have h4 : ¬ p false 0 5 := fun t => c600 h t _x4 _x16 _x18 h3 h1
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 h1 h0 _x13
  have h9 : ¬ p false 5 6 := fun t => c756 h h1 h0 _x13 _x16 _x18 t
  have h10 : ¬ p false 4 5 := fun t => c758 h h3 h0 _x13 t _x17 _x18
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : ¬ p true 1 6 := fun t => c16282 h h11 t _x20 _x13 h3 h1 _x8 _x15 _x35 _x4 _x1
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c16302 h h12 _x17 h11 h2 h13 _x27 h1 t h5 _x35 _x4 h7)
  exact c14221 h h11 _x20 _x13 _x4 h4 h6 h9 h1 _x15 _x16 _x8 h14
theorem c16938 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x17 : p false 3 5) (_x31 : ¬ p true 1 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 1 6 := fun t => c423 h _x26 h0 t _x41 _x34 _x35
  have h2 : ¬ p true 1 4 := fun t => c403 h _x26 h0 t _x41 _x36 _x35
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : ¬ p true 1 2 := fun t => c391 h _x26 h0 t _x36 _x41 _x40
  have h6 : ¬ p true 0 3 := fun t => c16302 h _x40 _x17 t _x41 h1 _x27 _x10 h5 _x36 _x35 _x4 h0
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p true 3 5 := fun t => c16312 h _x23 t h2 _x40 h6 _x31 _x41 h1 _x34 _x27 h5 _x35
  have h9 : ¬ p false 5 6 := fun t => c576 h _x4 h7 _x17 t _x11 h3
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c16308 h t _x26 h8 h2 h6 _x31 h1 _x34 _x27 h5 _x35)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : ¬ p true 3 6 := fun t => c729 h _x26 h4 _x41 t h10 _x35
  have h13 : ¬ p true 3 4 := fun t => c715 h _x27 h4 t h10 _x35 h11
  exact c1238 h h5 h2 _x31 h1 h6 h13 h8 h12
theorem c16939 (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p true 1 5 := fun t => c16933 h t _x6 _x18 _x16 _x14 _x15 _x4 _x8 _x1
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 0 2 := fun t => c16931 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 4 6 := fun t => c16935 h t _x17 _x6 _x18 _x16 _x14 _x15 _x4 _x8 _x1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c16936 h t h9 _x17 h1 _x18 _x16 h4 _x15 _x4 _x8 _x1)
  have h11 : ¬ p false 0 5 := fun t => c600 h t _x4 _x16 _x18 h10 h5
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c10284 h h12 t
  have h14 : ¬ p false 2 4 := fun t => c16937 h t h8 _x17 h1 _x18 _x16 h4 _x15 _x4 _x8 _x1
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c423 h h12 h7 t h9 h15 h4
  have h17 : ¬ p true 4 5 := fun t => c16938 h t h15 h12 h10 h9 _x17 h0 h1 h3 h4 h5 h6 _x4 _x1
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p true 1 2 := fun t => c16172 h _x18 h14 h9 _x6 h10 h18 h5 t _x15 _x14 _x4 _x1
  have h20 : ¬ p false 0 3 := fun t => c580 h _x4 t _x18 h10 h5 h18
  have h21 : ¬ p true 0 3 := fun t => c16307 h t h8 h16 h14 h1 h10 h5 h19 h13 _x15 _x14 _x4 _x1
  exact c3 h h20 h21
theorem c16940 (_x32 : p true 1 6) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x38 : p true 3 5) (_x18 : p false 3 6) (_x35 : p true 2 5) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 4 5 := fun t => c421 h h1 h2 _x32 _x36 _x35 t
  have h4 : ¬ p true 2 3 := fun t => c299 h _x26 h2 _x32 _x36 t _x38
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  exact c750 h _x10 h0 h6 _x18 _x20 h5
theorem c16941 (_x13 : p false 2 4) (_x32 : ¬ p true 1 6) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x31 : ¬ p true 1 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 3 4 := fun t => c719 h h2 h4 t h5 h3 _x36
  have h7 : ¬ p true 1 3 := fun t => c6727 h _x17 _x6 t
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 5 6 := fun t => c756 h _x10 h0 _x13 _x16 _x18 t
  have h10 : ¬ p false 0 3 := fun t => c246 h _x4 t _x18 h1 h0 _x13
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c1077 h _x1 _x2 h10 _x6 _x14 _x17 t h9)
  have h14 : ¬ p true 4 6 := fun t => c693 h h4 h12 h5 h3 _x36 t
  have h15 : ¬ p true 1 2 := fun t => c273 h h12 h8 t _x36 h11 h5
  have h16 : ¬ p true 2 4 := fun t => c697 h h4 h12 h5 h11 _x36 t
  have h17 : ¬ p false 2 3 := fun t => c750 h _x10 h0 t _x18 _x20 h13
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c1287 h h15 h7 _x31 _x32 h16 h6 t h14)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  exact c725 h h2 h4 h18 h5 h19 _x36
theorem c16942 (_x40 : p true 4 5) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 0 3 := fun t => c16300 h _x40 t _x20 _x13 _x27 _x11 _x10 _x8 _x15 _x35 _x4
  have h3 : ¬ p true 0 3 := fun t => c695 h _x27 t _x38 _x40 h0 h1
  exact c3 h h2 h3
theorem c16943 (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c16939 h t _x6 _x18 _x16 _x14 _x15 _x4 _x8 _x1
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 1 5 := fun t => c16933 h t _x6 _x18 _x16 _x14 _x15 _x4 _x8 _x1
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 2 := fun t => c16931 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p false 0 5 := fun t => c608 h t _x4 _x20 _x18 _x8 h7
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c16940 h t h10 _x20 h2 _x18 h6 h7 h8 _x1
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c16941 h t h11 _x20 h1 h3 _x6 _x18 h5 _x16 _x14 h7 h8 _x4 _x1
  have h14 : ¬ p true 4 5 := fun t => c16942 h t h13 h12 _x20 h2 h4 h6 h7 _x15 _x4 _x8
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c580 h _x4 t _x18 h12 h7 h15
  have h17 : ¬ p false 2 3 := fun t => c750 h h7 h0 t _x18 _x20 h15
  exact c922 h _x1 h16 h9 _x6 h17 h13 _x14 _x15
theorem c16944 (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x25 : p true 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 2 3 := fun t => c116 h _x4 h1 t h0 _x10 h2
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c727 h t _x25 _x41 _x36 h4 _x38
  have h6 : ¬ p true 5 6 := fun t => c629 h _x25 _x23 h4 _x38 t _x41
  exact c1699 h _x24 _x29 _x37 _x39 h5 _x31 _x40 h6
theorem c16945 (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 2 := fun t => c16931 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p true 1 5 := fun t => c16933 h t _x6 _x18 _x16 _x14 _x15 _x4 _x8 _x1
  have h9 : ¬ p false 3 5 := fun t => c16939 h t _x6 _x18 _x16 _x14 _x15 _x4 _x8 _x1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c6727 h h9 _x6 t
  have h12 : ¬ p true 3 4 := fun t => c719 h h7 h5 t h10 h2 h4
  have h13 : ¬ p false 4 6 := fun t => c16943 h t _x6 _x18 _x16 _x14 _x15 _x4 _x8 _x1
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c693 h h5 t h10 h2 h4 h14
  have h16 : ¬ p true 3 6 := fun t => c649 h h5 h1 h2 h10 t h14
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c16944 h t h16 h15 h14 h12 h11 h10 h8 h1 h3 h4 _x4 h5)
  have h18 : ¬ p true 1 6 := fun t => c421 h h5 h6 t h4 h2 h17
  have h19 : ¬ p true 1 4 := fun t => c399 h h7 h6 t h17 h2 h4
  have h20 : ¬ p true 1 2 := fun t => c387 h h7 h6 t h2 h17 h14
  have h21 : ¬ p true 2 3 := fun t => c725 h h7 h5 h17 h10 t h4
  exact c1240 h h20 h19 h8 h18 h15 h21 h12 h16
theorem c16946 (_x18 : p false 3 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c16931 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c16945 h t _x18 _x16 _x14 _x15 _x4 _x8 _x1)
  have h9 : ¬ p false 2 4 := fun t => c254 h h8 _x4 t h0 _x8 _x18
  have h10 : ¬ p false 5 6 := fun t => c594 h h8 _x4 _x16 _x8 h4 t
  have h11 : ¬ p false 4 5 := fun t => c602 h h8 _x4 t h4 _x8 _x18
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h15 : ¬ p true 1 6 := fun t => c427 h h6 h7 t h13 h3 h12
  have h16 : ¬ p true 1 4 := fun t => c401 h h2 h7 t h14 h13 h5
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : ¬ p false 0 5 := fun t => c600 h t _x4 _x16 _x18 h17 h4
  have h20 : ¬ p false 3 5 := fun t => c598 h h8 _x4 _x16 t h4 h17
  exact c16859 h _x18 h20 h1 h19 h10 _x15 h18 _x8 h8 h4 _x4
theorem c16947 (_x11 : ¬ p false 1 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p false 2 4 := fun t => c16147 h t _x11 _x20 _x17 h1 _x2 _x8 _x15 _x4 _x1
  have h7 : ¬ p true 4 5 := fun t => c421 h h3 h4 h5 h2 _x35 t
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : ¬ p true 2 3 := fun t => c183 h h3 h4 h5 h0 t h8
  have h11 : ¬ p false 2 3 := fun t => c16245 h t _x16 _x18 h9 _x20 _x17 _x11 h1 _x4 _x1
  exact c12 h h11 h10
theorem c16948 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c16946 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p false 0 2 := fun t => c16931 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c16947 h t _x20 _x17 h1 h3 _x16 h4 _x15 _x4 _x8 _x1)
  have h10 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 h9 _x8 _x17
  have h11 : ¬ p false 0 3 := fun t => c572 h _x4 t _x17 h5 h9 _x20
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : ¬ p true 1 3 := fun t => c10284 h h12 t
  have h15 : ¬ p true 3 4 := fun t => c721 h h12 h7 t h2 h6 h4
  have h16 : ¬ p true 1 5 := fun t => c289 h h13 h8 t h4 h6 h2
  have h17 : ¬ p true 4 5 := fun t => c701 h h7 h13 h2 h6 h4 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p true 1 2 := fun t => c16170 h _x20 h9 _x17 h18 h5 t _x8 _x15 _x14 _x4 _x1
  have h20 : ¬ p false 2 3 := fun t => c746 h h9 h0 t _x17 h18 _x20
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c16296 h _x17 h18 _x20 t h9 h5 _x8 _x15 _x14 _x4 _x1)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : ¬ p false 5 6 := fun t => c764 h _x8 h0 h21 _x20 t _x17
  have h24 : ¬ p true 4 6 := fun t => c729 h h12 h7 t h2 h22 h4
  have h25 : ¬ p true 1 6 := fun t => c303 h h12 h8 t h2 h22 h4
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c1287 h h19 h14 h16 h25 t h15 h17 h24)
  exact c709 h h12 h7 h27 h22 h2 h26
theorem c16949 (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16948 h t _x17 _x16 _x14 _x15 _x4 _x8 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p false 3 6 := fun t => c16946 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h4 : ¬ p false 0 2 := fun t => c16931 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : ¬ p false 2 4 := fun t => c16238 h t _x17 _x11 h6 _x8 _x15 h5 _x4 _x1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c1571 h h4 t h9 _x14 _x6 _x11 h3 h1)
  have h12 : ¬ p true 0 5 := fun t => c423 h t h7 h8 h2 h10 h5
  have h13 : ¬ p false 0 5 := fun t => c140 h t _x4 _x16 h11 h0 h6
  exact c5 h h13 h12
theorem c16950 (_x13 : p false 2 4) (_x32 : p true 1 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h2 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 h1 h0 _x13
  have h3 : ¬ p true 0 3 := fun t => c16282 h t _x32 _x20 _x13 _x11 h1 _x8 _x15 _x35 _x4 _x1
  exact c3 h h2 h3
theorem c16951 (_x32 : p true 1 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 4 5 := fun t => c421 h h2 h3 _x32 h1 _x35 t
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c16950 h t _x32 _x11 _x20 _x17 _x35 _x15 _x4 _x8 _x1
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c427 h h2 h3 _x32 t _x35 h7
  have h9 : ¬ p true 2 3 := fun t => c183 h h2 h3 _x32 _x39 t h7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  exact c742 h _x11 h0 h11 _x16 h5 h10
theorem c16952 (_x13 : p false 2 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h2 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 h1 h0 _x13
  have h3 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 _x17
  have h4 : ¬ p false 5 6 := fun t => c754 h _x11 h0 _x13 _x16 _x17 t
  exact c1127 h _x1 _x2 h2 h3 _x15 _x18 _x20 h4
theorem c16953 (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : ¬ p true 3 5 := fun t => c649 h h0 _x23 _x35 t _x39 _x41
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 1 5 := fun t => c409 h h0 h2 t _x35 _x36 _x41
  have h4 : ¬ p true 1 2 := fun t => c387 h _x27 h2 t _x35 _x40 _x41
  have h5 : ¬ p true 3 4 := fun t => c651 h _x27 _x23 _x35 _x40 t _x39
  have h6 : ¬ p true 0 3 := fun t => c701 h h0 t _x39 _x36 _x35 _x40
  have h7 : ¬ p true 2 3 := fun t => c723 h _x27 h0 _x40 _x35 t _x39
  have h8 : ¬ p true 1 4 := fun t => c399 h _x27 h2 t _x40 _x35 _x36
  exact c1241 h h4 h8 h3 _x32 h6 h7 h5 h1
theorem c16954 (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 3 6 := fun t => c16946 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 0 2 := fun t => c16931 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 4 6 := fun t => c16948 h t _x17 _x16 _x14 _x15 _x4 _x8 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c16949 h t _x17 _x6 _x16 _x14 _x15 _x4 _x8 _x1)
  have h14 : ¬ p true 1 6 := fun t => c16951 h t h13 h11 _x17 h3 _x16 h6 _x15 _x4 _x8 _x1
  have h15 : ¬ p false 2 4 := fun t => c16952 h t h13 h11 _x17 h2 h4 _x16 _x15 _x4 _x8 _x1
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 1 3 := fun t => c163 h h9 h10 t h3 h8 h16
  have h18 : ¬ p true 4 5 := fun t => c16953 h t h14 h12 h1 h3 h5 h6 h8 _x1
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p true 1 2 := fun t => c16173 h h13 _x17 h19 h7 h4 t _x8 _x15 _x14 _x4 _x1
  have h21 : ¬ p true 0 3 := fun t => c16307 h t h11 h14 h15 h1 h13 h7 h20 h17 _x15 _x14 _x4 _x1
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h23 : ¬ p false 2 3 := fun t => c116 h _x4 h22 t h0 h7 h19
  exact c16306 h h22 h23 _x6 h4 h19 h11 h15 h13 h7 _x8 _x14 _x4
theorem c16955 (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 3 6 := fun t => c16946 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p false 0 2 := fun t => c16931 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p false 3 5 := fun t => c16954 h t _x6 _x16 _x14 _x15 _x4 _x8 _x1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c6727 h h9 _x6 t
  have h12 : ¬ p true 3 4 := fun t => c719 h h8 h6 t h10 h4 h5
  have h13 : ¬ p true 1 5 := fun t => c293 h h3 h7 t h10 h1 h5
  have h14 : ¬ p true 2 4 := fun t => c711 h h8 h6 t h4 h10 h1
  have h15 : ¬ p true 4 5 := fun t => c661 h h6 h3 h5 h1 h10 t
  have h16 : ¬ p true 1 6 := fun t => c305 h h3 h7 t h1 h10 h4
  have h17 : ¬ p true 4 6 := fun t => c649 h h6 h3 h4 h10 h1 t
  have h18 : ¬ p true 1 2 := fun t => c267 h h8 h7 t h4 h10 h1
  exact c1287 h h18 h11 h13 h16 h14 h12 h15 h17
theorem c16956 (_x17 : p false 3 5) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h1 : ¬ p false 5 6 := fun t => c594 h _x6 _x4 _x16 _x8 h0 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 1 6 := fun t => c598 h _x6 _x4 _x16 _x17 h0 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p false 2 4 := fun t => c16238 h t _x17 h5 h0 _x8 _x15 _x35 _x4 _x1
  have h8 : ¬ p true 2 4 := fun t => c427 h h3 h4 h6 h2 _x35 t
  exact c13 h h7 h8
theorem c16957 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 2 := fun t => c16931 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p false 3 6 := fun t => c16946 h t _x16 _x14 _x15 _x4 _x8 _x1
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c16955 h t _x16 _x14 _x15 _x4 _x8 _x1)
  have h10 : ¬ p false 5 6 := fun t => c594 h h9 _x4 _x16 _x8 h1 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c285 h h6 h4 t h8 h11 h0
  have h13 : ¬ p true 3 4 := fun t => c655 h h3 h6 h0 h11 h8 t
  have h14 : ¬ p false 3 5 := fun t => c16956 h t h9 _x16 h0 _x15 _x4 _x8 _x1
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c293 h h6 h4 t h15 h8 h2
  have h17 : ¬ p true 4 5 := fun t => c661 h h3 h6 h2 h8 h15 t
  have h18 : ¬ p true 1 6 := fun t => c305 h h6 h4 t h8 h15 h0
  have h19 : ¬ p true 4 6 := fun t => c649 h h3 h6 h0 h15 h8 t
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : ¬ p false 0 5 := fun t => c620 h h9 t h20 _x16 _x8 h21
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h24 : ¬ p true 2 4 := fun t => c713 h h23 h3 t h2 h8 h15
  have h25 : ¬ p true 1 2 := fun t => c271 h h23 h4 t h2 h8 h15
  exact c1287 h h25 h12 h16 h18 h24 h13 h17 h19
theorem c16958 (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c16957 h t _x14 _x15 _x4 _x8 _x1
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : ¬ p false 2 4 := fun t => c16238 h t _x17 _x11 h4 _x8 _x15 h3 _x4 _x1
  have h10 : ¬ p true 4 5 := fun t => c421 h h6 h7 h8 h5 h3 t
  have h11 : ¬ p true 2 3 := fun t => c179 h h6 h7 h8 h5 t h2
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h15 : ¬ p true 0 3 := fun t => c181 h t h7 h8 h5 h12 h2
  have h16 : ¬ p false 0 3 := fun t => c116 h _x4 t h14 h0 h4 h13
  exact c3 h h16 h15
theorem c16959 (_x32 : p true 1 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c16958 h t _x17 _x14 _x15 _x4 _x8 _x1)
  have h2 : ¬ p false 3 4 := fun t => c16957 h t _x14 _x15 _x4 _x8 _x1
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 4 5 := fun t => c421 h h7 h8 _x32 h6 h4 t
  have h10 : ¬ p true 2 3 := fun t => c179 h h7 h8 _x32 h6 t h3
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 4 6 := fun t => c746 h h1 h0 h12 _x17 h11 t
  have h14 : ¬ p false 0 3 := fun t => c116 h _x4 t h12 h0 h5 h11
  have h15 : ¬ p false 2 4 := fun t => c16950 h t _x32 h1 h13 _x17 h4 _x15 _x4 _x8 _x1
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  exact c181 h h16 h8 _x32 h6 h17 h3
theorem c16960 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c16958 h t _x17 _x14 _x15 _x4 _x8 _x1)
  have h2 : ¬ p false 3 4 := fun t => c16957 h t _x14 _x15 _x4 _x8 _x1
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p false 2 4 := fun t => c762 h h5 h0 t _x20 _x18 _x17
  have h8 : ¬ p false 0 3 := fun t => c572 h _x4 t _x17 h5 h1 _x20
  have h9 : ¬ p false 4 5 := fun t => c16296 h _x17 t _x20 h7 h1 h5 _x8 _x15 _x14 _x4 _x1
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  exact c687 h _x27 h10 h3 h11 h4 h6
theorem c16961 (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x18 : p false 3 6) (_x38 : ¬ p true 3 5) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 2 := fun t => c387 h _x27 _x22 t _x35 _x40 _x41
  have h2 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  have h3 : ¬ p true 0 3 := fun t => c687 h _x27 t _x37 _x40 _x35 _x36
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h6 : ¬ p false 0 5 := fun t => c592 h t _x4 h4 _x11 _x18 _x17
  have h7 : ¬ p false 2 4 := fun t => c126 h _x4 h5 _x17 _x10 h0 t
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h10 : ¬ p true 2 3 := fun t => c731 h _x27 h8 _x35 t _x37 _x41
  exact c16308 h h10 h8 _x38 h2 h3 _x31 _x32 h9 _x27 h1 _x35
theorem c16962 (_x18 : p false 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c16957 h t _x14 _x15 _x4 _x8 _x1
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 3 5 := fun t => c719 h _x27 h4 h2 t h3 h5
  have h7 : ¬ p true 1 6 := fun t => c16959 h t _x17 _x14 _x15 _x4 _x8 _x1
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c16958 h t _x17 _x14 _x15 _x4 _x8 _x1)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 4 6 := fun t => c16960 h t _x18 _x27 _x17 _x14 _x15 _x4 _x8 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c409 h h4 h10 t h3 h5 h12
  have h14 : ¬ p true 4 5 := fun t => c16961 h t h13 h12 _x18 h6 _x27 h7 h8 _x17 h2 h3 h9 h5 _x4 h10
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c72 h _x4 t h0 _x8 _x17 h15
  have h17 : ¬ p true 1 2 := fun t => c16173 h h8 _x17 h15 h9 h16 t _x8 _x15 _x14 _x4 _x1
  have h18 : ¬ p false 0 3 := fun t => c580 h _x4 t _x18 h8 h9 h15
  have h19 : ¬ p false 2 4 := fun t => c758 h h8 h0 t h15 _x17 _x18
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h22 : ¬ p true 1 3 := fun t => c161 h h20 h10 t h2 h12 h5
  exact c16307 h h21 h11 h7 h19 _x27 h8 h9 h17 h22 _x15 _x14 _x4 _x1
theorem c16963 (_x40 : p true 4 5) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 1 4 := fun t => c399 h _x27 h2 t _x40 _x35 _x36
  have h4 : ¬ p true 2 3 := fun t => c723 h _x27 h1 _x40 _x35 t _x39
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  exact c130 h _x5 _x4 h5 h0 h6 _x17
theorem c16964 (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 6 := fun t => c16959 h t _x17 _x14 _x15 _x4 _x8 _x1
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c16958 h t _x17 _x14 _x15 _x4 _x8 _x1)
  have h3 : ¬ p false 3 4 := fun t => c16957 h t _x14 _x15 _x4 _x8 _x1
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p false 3 6 := fun t => c16962 h t h10 _x17 _x14 _x15 _x4 _x8 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c151 h h8 h9 t h7 h12 h4
  have h14 : ¬ p true 0 5 := fun t => c721 h t h8 h4 h12 h7 h5
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c134 h h15 _x4 t h0 _x8 _x17
  have h17 : ¬ p false 4 6 := fun t => c606 h h15 _x4 t h2 _x8 _x17
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : ¬ p true 1 3 := fun t => c159 h h10 h9 t h4 h18 h7
  have h20 : ¬ p true 0 3 := fun t => c16307 h t h17 h1 h16 h10 h2 h6 h13 h19 _x15 _x14 _x4 _x1
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p true 4 5 := fun t => c16963 h t h15 h12 h10 _x17 h5 h7 _x4 _x1
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h24 : ¬ p false 0 2 := fun t => c72 h _x4 t h0 _x8 _x17 h23
  have h25 : ¬ p false 2 3 := fun t => c116 h _x4 h21 t h0 h6 h23
  exact c16306 h h21 h25 _x6 h24 h23 h17 h16 h2 h6 _x8 _x14 _x4
theorem c16965 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c16964 h t _x17 _x14 _x15 _x4 _x8 _x1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c16958 h t _x17 _x14 _x15 _x4 _x8 _x1)
  have h4 : ¬ p false 4 5 := fun t => c604 h h2 _x4 t _x17 _x8 h3
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h8 : ¬ p false 0 2 := fun t => c314 h h2 t h0 h7 _x17 _x18
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p false 1 4 := fun t => c590 h h2 _x4 t h7 _x17 _x18
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c401 h h9 h6 h11 h5 t h1
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c254 h h2 _x4 t h0 _x8 _x18
  have h15 : ¬ p false 3 4 := fun t => c16957 h t _x14 _x15 _x4 _x8 _x1
  have h16 : ¬ p false 0 3 := fun t => c572 h _x4 t _x17 h7 h3 _x20
  exact c16321 h _x17 h13 h15 h16 h8 h14 _x20 h2 h3 h7 _x8 _x15 _x14 _x4 _x1
theorem c16966 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c16964 h t _x17 _x14 _x15 _x4 _x8 _x1)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c16958 h t _x17 _x14 _x15 _x4 _x8 _x1)
  have h2 : ¬ p false 4 5 := fun t => c604 h h0 _x4 t _x17 _x8 h1
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 4 6 := fun t => c16965 h t _x18 _x17 _x14 _x15 _x4 _x8 _x1
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c16337 h _x17 t h2 _x18 h7 h0 h1 h4 _x15 _x14 _x4)
  exact c16336 h h9 _x18 h8 h0 h4 h5 h3 _x4 h6
theorem c16967 (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c16957 h t _x14 _x15 _x4 _x8 _x1
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c16958 h t _x17 _x14 _x15 _x4 _x8 _x1)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c16964 h t _x17 _x14 _x15 _x4 _x8 _x1)
  have h8 : ¬ p false 4 5 := fun t => c604 h h7 _x4 t _x17 _x8 h6
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p false 3 6 := fun t => c16966 h t _x17 _x14 _x15 _x4 _x8 _x1
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c721 h t h5 h1 h11 h4 h2
  have h13 : ¬ p true 0 3 := fun t => c701 h h5 t h11 h4 h2 h9
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 4 6 := fun t => c606 h h14 _x4 t h6 _x8 _x17
  exact c16341 h _x17 h11 h9 h15 h16 h7 h6 h3 _x8 _x15 _x14 _x4
theorem c16968 (_x32 : p true 1 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 4 5 := fun t => c421 h h1 h2 _x32 _x36 _x35 t
  have h4 : ¬ p true 0 3 := fun t => c301 h t h2 _x32 _x36 _x35 _x38
  have h5 : ¬ p true 2 3 := fun t => c179 h h1 h2 _x32 _x36 t _x37
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  exact c116 h _x4 h7 h8 h0 _x10 h6
theorem c16969 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c16957 h t _x14 _x15 _x4 _x8 _x1
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p false 3 5 := fun t => c16967 h t _x14 _x15 _x4 _x8 _x1
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 6 := fun t => c719 h t h4 h2 h7 h3 h5
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h11 : ¬ p false 4 5 := fun t => c602 h h9 _x4 t h10 _x8 _x18
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c254 h h9 _x4 t h0 _x8 _x18
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 1 3 := fun t => c11418 h h6 h8 t
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h17 : ¬ p true 1 2 := fun t => c31 h h4 h16 t h3 h7 h2
  have h18 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 _x8 _x18 _x20
  have h19 : ¬ p false 0 5 := fun t => c608 h t _x4 _x20 _x18 _x8 h10
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h22 : ¬ p true 3 6 := fun t => c661 h h4 h20 h5 t h7 h12
  have h23 : ¬ p true 5 6 := fun t => c667 h h4 h20 h5 t h7 h2
  have h24 : ¬ p true 1 4 := fun t => c53 h h20 h16 t h2 h7 h3
  have h25 : ¬ p true 1 5 := fun t => c65 h h20 h16 t h7 h2 h14
  have h26 : ¬ p true 4 6 := fun t => c663 h h21 h20 h5 t h2 h7
  exact c1388 h h17 h15 h24 h25 h8 h22 h26 h23
theorem c16970 (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 3 4 := fun t => c16957 h t _x14 _x15 _x4 _x8 _x1
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 3 5 := fun t => c16967 h t _x14 _x15 _x4 _x8 _x1
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c16968 h t h7 h5 h3 h2 h1 _x4 _x1
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : ¬ p true 0 6 := fun t => c719 h t h9 h5 h7 h3 h1
  have h11 : ¬ p true 1 3 := fun t => c11418 h h6 h10 t
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p true 1 2 := fun t => c31 h h9 h13 t h3 h7 h5
  have h15 : ¬ p false 2 4 := fun t => c254 h h12 _x4 t h0 _x8 _x18
  have h16 : ¬ p false 4 5 := fun t => c602 h h12 _x4 t h2 _x8 _x18
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h19 : ¬ p false 4 6 := fun t => c16969 h t _x18 _x14 _x15 _x4 _x8 _x1
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p true 1 5 := fun t => c409 h h9 h13 t h3 h1 h20
  have h22 : ¬ p false 2 3 := fun t => c16336 h t _x18 h20 h12 h2 h1 h3 _x4 h13
  have h23 : ¬ p true 0 3 := fun t => c693 h h9 t h7 h3 h1 h20
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : ¬ p true 0 5 := fun t => c727 h t h9 h20 h1 h24 h7
  have h26 : ¬ p true 5 6 := fun t => c3002 h t h20 h24 h1 h18 h17 h7 h5 h3
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h25)
  have h28 : p true 0 2 := Classical.byContradiction (fun t => c899 h t h23 h25 h10 h14 h11 h21 h8)
  have h29 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h26)
  have h30 : ¬ p true 1 4 := fun t => c53 h h28 h13 t h5 h7 h3
  have h31 : ¬ p false 1 4 := fun t => c588 h h27 _x4 t _x8 _x18 h29
  exact c9 h h31 h30
theorem c16971 (_x40 : p true 4 5) (_x39 : p true 3 6) (_x32 : ¬ p true 1 6) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c721 h t _x25 _x37 _x39 _x36 _x35
  have h1 : ¬ p true 0 6 := fun t => c719 h t _x25 _x37 _x38 _x35 _x36
  have h2 : ¬ p true 0 3 := fun t => c701 h _x25 t _x39 _x36 _x35 _x40
  have h3 : ¬ p true 0 2 := fun t => c661 h _x25 t _x36 _x39 _x38 _x40
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c900 h h3 h2 h0 h1 _x28 _x29 t _x32)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c899 h h3 h2 h0 h1 _x28 _x29 t _x32)
  exact c841 h h5 h4 _x37 _x39 _x36 _x35
theorem c16972 (_x20 : p false 4 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c490 h _x6 _x5 _x10 h0 t _x20
  have h2 : ¬ p false 0 2 := fun t => c438 h _x5 t h0 _x11 _x20 _x19
  have h3 : ¬ p false 0 3 := fun t => c554 h _x6 t _x8 _x10 _x19 _x20
  exact c1418 h h2 h1 _x14 _x15 h3 _x16 _x17 _x18
theorem c16973 (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 3 4 := fun t => c16957 h t _x14 _x15 _x4 _x8 _x1
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p false 3 5 := fun t => c16967 h t _x14 _x15 _x4 _x8 _x1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c719 h t h2 h6 h8 h4 h1
  have h10 : ¬ p true 1 2 := fun t => c31 h h2 h3 t h4 h8 h6
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : ¬ p true 1 3 := fun t => c11418 h h7 h9 t
  have h13 : ¬ p true 1 6 := fun t => c16968 h t h8 h6 h4 h0 h1 _x4 _x1
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c16970 h t _x14 _x15 _x4 _x8 _x1
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c721 h t h2 h6 h16 h1 h4
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : ¬ p true 4 5 := fun t => c16971 h t h16 h13 h12 h10 h8 h6 h4 h1 h2
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c16972 h t h20 h18 h15 h14 h11 h7 h5 _x14 h0 _x15 _x8
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h23 : ¬ p true 1 5 := fun t => c409 h h2 h3 t h4 h1 h22
  have h24 : ¬ p true 0 3 := fun t => c693 h h2 t h8 h4 h1 h22
  have h25 : ¬ p true 0 2 := fun t => c649 h h2 t h4 h8 h16 h22
  exact c899 h h25 h24 h17 h9 h10 h12 h23 h13
theorem c16974 (_x27 : p true 0 6) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 1 6 := fun t => c421 h h2 h1 t h3 _x35 _x40
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h8 : ¬ p true 1 4 := fun t => c399 h _x27 h1 t _x40 _x35 h3
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c768 h h9 h0 h6 _x17 _x18 t
  have h11 : ¬ p false 2 4 := fun t => c830 h h5 h9 t h6 _x17 _x18
  have h12 : ¬ p false 0 5 := fun t => c592 h t _x4 h9 h5 _x18 _x17
  have h13 : ¬ p false 0 2 := fun t => c102 h _x4 t h6 _x17 _x8 h9
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h18 : ¬ p true 1 5 := fun t => c409 h h2 h1 t _x35 h3 h14
  exact c16938 h _x40 h15 h16 h5 h14 _x17 h18 _x27 h17 _x35 h7 h3 _x4 _x1
theorem c16975 (_x40 : p true 4 5) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 1 6 := fun t => c421 h h4 h5 t h3 _x35 _x40
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 0 6 := fun t => c16974 h t _x40 _x18 _x17 _x35 _x15 _x4 _x8 _x1
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c16862 h _x18 t _x8 h9 h2 h1 _x4
  have h11 : ¬ p false 0 5 := fun t => c374 h h9 t h1 h0 _x8 _x18
  have h12 : ¬ p false 3 4 := fun t => c16956 h _x17 h9 t _x35 _x15 _x4 _x8 _x1
  have h13 : ¬ p false 0 2 := fun t => c330 h h9 t h1 h2 _x8 _x18
  have h14 : ¬ p false 2 4 := fun t => c254 h h9 _x4 t h0 _x8 _x18
  have h15 : ¬ p false 4 5 := fun t => c602 h h9 _x4 t h2 _x8 _x18
  have h16 : ¬ p false 0 3 := fun t => c364 h h9 t _x17 h1 h0 h7
  exact c1036 h _x1 h13 h16 h11 h10 h14 h12 h15
theorem c16976 (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h2 : ¬ p true 4 5 := fun t => c16975 h t _x18 _x17 _x35 _x15 _x4 _x8 _x1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c772 h _x8 h0 h1 h3 t _x18
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h1 h3
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h9 : ¬ p false 0 6 := fun t => c602 h t _x4 h3 h8 _x8 _x18
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h14 : ¬ p false 2 4 := fun t => c16238 h t _x17 _x11 h8 _x8 _x15 _x35 _x4 _x1
  have h15 : ¬ p false 3 4 := fun t => c16936 h _x11 h5 _x17 h10 _x18 t _x35 _x15 _x4 _x8 _x1
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  exact c181 h h7 h12 h13 h11 h16 h17
theorem c16977 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 4 5 := fun t => c16975 h t _x18 _x17 _x35 _x15 _x4 _x8 _x1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c72 h _x4 t h0 _x8 _x17 h5
  have h7 : ¬ p false 0 6 := fun t => c602 h t _x4 h5 h2 _x8 _x18
  have h8 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h1 h5
  have h9 : ¬ p false 4 6 := fun t => c772 h _x8 h0 h1 h5 t _x18
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c16976 h t _x18 _x17 _x35 _x15 _x4 _x8 _x1)
  have h13 : ¬ p false 3 4 := fun t => c770 h h12 h0 h1 h5 t _x18
  have h14 : ¬ p false 2 4 := fun t => c758 h h12 h0 t h5 _x17 _x18
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c1030 h _x1 h6 h8 h7 t h14 h13 h9)
  have h17 : ¬ p true 0 5 := fun t => c689 h t h10 h15 h11 h3 _x35
  have h18 : ¬ p false 0 5 := fun t => c592 h t _x4 h16 h12 _x18 _x17
  exact c5 h h18 h17
theorem c16978 (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c16977 h t _x17 _x35 _x15 _x4 _x8 _x1
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : ¬ p false 2 4 := fun t => c16238 h t _x17 _x11 h4 _x8 _x15 _x35 _x4 _x1
  have h10 : ¬ p true 4 5 := fun t => c421 h h6 h7 h8 h5 _x35 t
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : ¬ p true 2 3 := fun t => c183 h h6 h7 h8 h2 t h11
  have h14 : ¬ p false 0 2 := fun t => c72 h _x4 t h0 _x8 _x17 h12
  have h15 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h3 h12
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h18 : ¬ p true 3 4 := fun t => c185 h h17 h7 h8 h2 t h11
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p false 0 5 := fun t => c138 h t _x4 h19 _x8 h0 h3
  have h21 : ¬ p false 4 6 := fun t => c16245 h h16 h19 h1 h12 t _x17 _x11 h4 _x4 _x1
  exact c1131 h _x1 h14 h15 h20 _x11 _x15 h1 h21
theorem c16979 (_x3 : p false 0 3) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c16523 h _x3 _x35 t _x36 _x17 _x8 _x14 _x4 _x22
  have h2 : ¬ p false 0 6 := fun t => c364 h t _x3 _x17 _x14 h0 _x11
  exact c6 h h2 h1
theorem c16980 (_x20 : p false 4 6) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x25 : p true 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 _x11 _x8 _x17
  have h2 : ¬ p false 3 4 := fun t => c766 h _x11 h0 _x14 _x17 t _x20
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  exact c721 h h3 _x25 h4 _x39 _x36 _x35
theorem c16981 (_x17 : p false 3 5) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 6 := fun t => c16977 h t _x17 _x35 _x15 _x4 _x8 _x1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c16978 h t _x17 _x35 _x15 _x4 _x8 _x1)
  have h9 : ¬ p false 0 3 := fun t => c16979 h t h8 _x17 _x35 h1 h3 _x4 _x8 h5
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c701 h h4 h10 h7 h3 _x35 t
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c484 h t _x4 h12 h1 h0 h8
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 1 3 := fun t => c16760 h _x8 h3 t _x17 h14 h1 _x4 h5
  have h16 : ¬ p false 4 6 := fun t => c16980 h t h8 h7 _x17 _x35 h1 h3 _x4 _x8 h4
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : ¬ p false 2 4 := fun t => c16286 h _x17 h12 h10 h16 t h8 h2 _x8 _x15 _x35 _x4 _x1
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 1 4 := fun t => c169 h h10 h5 t h19 h3 h7
  have h21 : ¬ p true 0 5 := fun t => c703 h t h10 h7 h17 h19 _x35
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  exact c16742 h h22 h23 h3 h7 h17 h15 _x17 h14 h2 h1 _x4 h5
theorem c16982 (_x32 : p true 1 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c16981 h t _x35 _x15 _x4 _x8 _x1
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 4 5 := fun t => c421 h h5 h6 _x32 h4 _x35 t
  have h8 : ¬ p true 0 3 := fun t => c301 h t h6 _x32 h4 _x35 h2
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  exact c108 h _x4 h10 _x8 h0 h3 h9
theorem c16983 (_x27 : p true 0 6) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p true 1 6 := fun t => c16982 h t _x35 _x15 _x4 _x8 _x1
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p false 3 5 := fun t => c16981 h t _x35 _x15 _x4 _x8 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 1 4 := fun t => c399 h _x27 h8 t _x40 _x35 h6
  have h10 : ¬ p true 3 4 := fun t => c719 h _x27 h7 t h3 _x35 h6
  have h11 : ¬ p true 2 3 := fun t => c725 h _x27 h7 _x40 h3 t h6
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h15 : ¬ p false 0 2 := fun t => c98 h _x4 t h4 h5 _x8 h13
  have h16 : ¬ p false 0 3 := fun t => c120 h _x4 t h14 h4 h5 h12
  have h17 : ¬ p false 4 6 := fun t => c850 h h1 h5 h4 h14 h13 t
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  exact c665 h h19 h18 h6 h20 _x40 h3
theorem c16984 (_x40 : p true 4 5) (_x18 : p false 3 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 6 := fun t => c16982 h t _x35 _x15 _x4 _x8 _x1
  have h2 : ¬ p false 3 5 := fun t => c16981 h t _x35 _x15 _x4 _x8 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 0 6 := fun t => c16983 h t _x40 _x35 _x15 _x4 _x8 _x1
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p true 1 3 := fun t => c11418 h h2 h8 t
  have h11 : ¬ p false 1 4 := fun t => c16862 h _x18 t _x8 h9 h5 h4 _x4
  have h12 : ¬ p false 0 5 := fun t => c374 h h9 t h4 h0 _x8 _x18
  have h13 : ¬ p false 0 2 := fun t => c330 h h9 t h4 h5 _x8 _x18
  have h14 : ¬ p false 2 4 := fun t => c254 h h9 _x4 t h0 _x8 _x18
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h19 : ¬ p true 5 6 := fun t => c401 h h17 h7 h15 _x40 t h6
  have h20 : ¬ p true 2 3 := fun t => c57 h h17 h7 h15 _x40 h3 t
  have h21 : ¬ p true 0 3 := fun t => c49 h t h7 h15 h18 _x35 h3
  have h22 : ¬ p true 4 6 := fun t => c403 h h16 h7 h15 t h6 _x35
  have h23 : ¬ p true 3 4 := fun t => c53 h h17 h7 h15 t h3 _x35
  exact c1759 h h21 h10 h20 h23 h8 h1 h22 h19
theorem c16985 (_x18 : p false 3 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 6 := fun t => c16982 h t _x35 _x15 _x4 _x8 _x1
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c16981 h t _x35 _x15 _x4 _x8 _x1
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : ¬ p true 4 5 := fun t => c16984 h t _x18 _x35 _x15 _x4 _x8 _x1
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c602 h t _x4 h10 h6 _x8 _x18
  have h12 : ¬ p false 3 4 := fun t => c770 h h2 h0 h5 h10 t _x18
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  exact c719 h h13 h8 h14 h4 _x35 h7
theorem c16986 (_x40 : p true 4 5) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 3 6 := fun t => c16985 h t _x35 _x15 _x4 _x8 _x1
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p false 3 5 := fun t => c16981 h t _x35 _x15 _x4 _x8 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 0 6 := fun t => c16983 h t _x40 _x35 _x15 _x4 _x8 _x1
  have h10 : ¬ p true 0 2 := fun t => c661 h h7 t h6 h1 h3 _x40
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h13 : ¬ p false 3 4 := fun t => c98 h _x4 h12 h4 h5 _x8 t
  have h14 : ¬ p false 1 4 := fun t => c16863 h h12 h13 t _x8 h11 h5 h4 _x4
  exact c16872 h h12 h13 _x15 h14 _x8 h11 h5 h4 _x4 h8
theorem c16987 (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 3 5 := fun t => c16981 h t _x35 _x15 _x4 _x8 _x1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c16982 h t _x35 _x15 _x4 _x8 _x1
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c16985 h t _x35 _x15 _x4 _x8 _x1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c16986 h t _x35 _x15 _x4 _x8 _x1
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h1 h12
  have h14 : ¬ p false 0 6 := fun t => c484 h t _x4 h12 h1 h0 h8
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h17 : ¬ p true 1 3 := fun t => c6727 h h5 h14 t
  have h18 : ¬ p true 1 5 := fun t => c289 h h15 h4 t _x35 h2 h10
  have h19 : ¬ p true 4 6 := fun t => c693 h h3 h15 h6 _x35 h2 t
  have h20 : ¬ p true 3 4 := fun t => c719 h h16 h3 t h6 _x35 h2
  have h21 : ¬ p true 2 4 := fun t => c711 h h16 h3 t _x35 h6 h10
  have h22 : ¬ p true 1 2 := fun t => c267 h h16 h4 t _x35 h6 h10
  exact c1287 h h22 h17 h18 h7 h21 h20 h11 h19
theorem c16988 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 2 := fun t => c98 h _x4 t h1 h2 _x8 _x16
  have h6 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h1
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : ¬ p true 2 4 := fun t => c419 h h8 h4 _x32 h3 t _x40
  have h10 : ¬ p true 1 4 := fun t => c459 h h8 h7 h3 _x32 t _x40
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h13 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 h2 h0 h11
  have h14 : ¬ p false 4 6 := fun t => c762 h h2 h0 h11 t _x18 _x17
  exact c16723 h h11 h5 h13 h12 h6 _x15 _x18 h14 _x8 _x17 h1 _x1
theorem c16989 (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h3 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 _x8 _x18 _x20
  have h4 : ¬ p false 4 5 := fun t => c772 h _x8 h0 h1 t _x20 _x18
  have h5 : ¬ p false 0 5 := fun t => c608 h t _x4 _x20 _x18 _x8 h2
  have h6 : ¬ p false 2 4 := fun t => c822 h h2 _x8 _x18 _x20 t h1
  have h7 : ¬ p false 1 4 := fun t => c768 h t h0 h1 _x17 _x18 _x20
  exact c1026 h _x1 h3 h5 _x6 h7 h6 _x16 h4
theorem c16990 (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16989 h t _x6 _x16 _x18 _x17 _x15 _x4 _x8 _x1
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h4 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 h3 h0 _x13
  have h5 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 _x17
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c1018 h _x1 h4 h5 _x6 t _x16 _x19 h1)
  have h7 : ¬ p false 0 2 := fun t => c102 h _x4 t h2 _x17 _x8 h6
  exact c16723 h _x13 h7 h4 h6 h5 _x15 _x18 h1 _x8 _x17 h2 _x1
theorem c16991 (_x13 : ¬ p false 2 4) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : ¬ p true 0 3 := fun t => c181 h t _x22 _x32 h3 h4 h2
  have h6 : ¬ p true 1 5 := fun t => c411 h h1 _x22 t _x40 h4 h3
  have h7 : ¬ p true 0 5 := fun t => c419 h t _x22 _x32 h3 h4 _x40
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : ¬ p false 1 4 := fun t => c128 h _x4 h8 _x17 _x14 h0 t
  exact c16728 h h8 h10 _x13 h9 _x15 _x16 _x18 _x6 _x41 h6 _x29 _x10 _x14 _x4 _x22
theorem c16992 (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p false 3 4 := fun t => c16988 h t _x18 _x17 h1 _x40 _x15 _x4 _x8 _x1
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p true 1 3 := fun t => c16760 h _x8 h5 t _x17 h7 h3 _x4 h6
  have h9 : ¬ p false 4 6 := fun t => c16989 h t _x6 h2 _x18 _x17 _x15 _x4 _x8 _x1
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c16991 h t h10 h8 _x6 h2 _x18 _x17 h1 _x40 h3 h4 _x15 _x4 h6)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c16990 h h11 t _x6 h2 _x18 _x17 _x15 _x4 _x8 _x1)
  have h13 : ¬ p false 0 2 := fun t => c72 h _x4 t h0 _x8 _x17 h12
  exact c16165 h h11 _x11 _x17 h12 h4 h13 _x8 _x15 _x4 _x1
theorem c16993 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 4 := fun t => c16988 h t _x18 _x17 h1 _x40 _x15 _x4 _x8 _x1
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c179 h h4 h5 h1 h3 t h7
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c16992 h t _x18 _x17 _x11 _x40 _x15 _x4 _x8 _x1)
  have h11 : ¬ p false 0 5 := fun t => c370 h h10 t h2 h0 h9 _x18
  have h12 : ¬ p false 2 4 := fun t => c254 h h10 _x4 t h0 _x8 _x18
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  exact c419 h h13 h5 h1 h3 h14 _x40
theorem c16994 (_x16 : p false 3 4) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c16993 h t _x17 _x11 _x40 _x15 _x4 _x8 _x1
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 0 2 := fun t => c98 h _x4 t h3 h4 _x8 _x16
  have h8 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h3
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c419 h h9 h6 h2 h5 t _x40
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c16147 h h11 _x11 t _x17 h4 h7 _x8 _x15 _x4 _x1
  exact c14340 h _x4 h1 _x11 h3 h12 _x1 h11 h8 h4 _x15 _x16 _x8
theorem c16995 (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 3 6 := fun t => c16993 h t _x17 _x11 _x40 _x15 _x4 _x8 _x1
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c16994 h t _x17 _x11 _x40 _x15 _x4 _x8 _x1
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c179 h h5 h6 h1 h4 t h10
  have h12 : ¬ p true 0 5 := fun t => c539 h t h6 h1 h8 h10 _x40
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : ¬ p false 2 4 := fun t => c134 h h14 _x4 t h0 _x8 _x17
  have h16 : ¬ p false 1 4 := fun t => c130 h h14 _x4 t h0 h13 _x17
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : ¬ p true 0 3 := fun t => c181 h t h6 h1 h4 h17 h10
  have h19 : ¬ p true 0 2 := fun t => c185 h t h6 h1 h8 h10 h17
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h22 : ¬ p false 4 5 := fun t => c108 h _x4 h20 _x8 h0 h2 t
  have h23 : ¬ p false 0 6 := fun t => c16872 h h21 h9 _x15 h16 _x8 t h3 h2 _x4 h6
  exact c1816 h h16 h15 h9 h22 h23 _x11 _x15 h7
theorem c16996 (_x16 : p false 3 4) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c98 h _x4 t _x14 _x10 _x8 _x16
  have h2 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 _x14
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h5 : ¬ p true 0 3 := fun t => c16831 h _x36 h3 _x40 _x18 t _x8 _x38 _x27 _x10 _x14
  have h6 : ¬ p true 2 4 := fun t => c419 h h4 _x22 _x32 _x36 t _x40
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  exact c112 h _x4 h7 _x8 _x10 _x14 h8
theorem c16997 (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : ¬ p false 3 5 := fun t => c16995 h t _x11 _x40 _x15 _x4 _x8 _x1
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c541 h h2 h0 h1 t h4 _x40
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 2 5 := fun t => c16987 h t _x15 _x4 _x8 _x1
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p true 1 3 := fun t => c6727 h h3 _x6 t
  have h13 : ¬ p true 2 3 := fun t => c725 h h11 h2 _x40 h4 t h10
  have h14 : ¬ p false 3 4 := fun t => c16996 h t h11 h6 h4 h1 _x40 h8 h9 h10 _x4 _x8 h0
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p false 4 6 := fun t => c16807 h t h6 h15 h10 _x8 h4 h11 h9 h8 _x4
  have h17 : ¬ p true 5 6 := fun t => c547 h h2 h0 h1 t h4 h15
  have h18 : ¬ p true 1 5 := fun t => c599 h h11 h2 h15 h4 t h1
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h20 : ¬ p true 0 5 := fun t => c543 h t h0 h1 h19 h15 h4
  have h21 : ¬ p true 0 3 := fun t => c545 h t h0 h1 h19 _x40 h4
  exact c1705 h h21 h12 h13 h5 h20 h18 h7 h17
theorem c16998 (_x11 : ¬ p false 1 6) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : ¬ p false 3 5 := fun t => c16995 h t _x11 _x40 _x15 _x4 _x8 _x1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c541 h h4 h5 h6 t h8 _x40
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c16997 h t _x11 _x40 _x15 _x4 _x8 _x1)
  have h12 : ¬ p false 1 4 := fun t => c16862 h h10 t _x8 h11 h2 h1 _x4
  have h13 : ¬ p false 0 5 := fun t => c374 h h11 t h1 h0 _x8 h10
  have h14 : ¬ p false 0 2 := fun t => c330 h h11 t h1 h2 _x8 h10
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  exact c459 h h16 h17 h3 h6 h15 _x40
theorem c16999 (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 1 3 := fun t => c16760 h _x8 h3 t _x17 h4 h2 _x4 h1
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c16998 h t _x40 _x15 _x4 _x8 _x1)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h8 : ¬ p false 3 4 := fun t => c16988 h t _x18 _x17 _x32 _x40 _x15 _x4 _x8 _x1
  have h9 : ¬ p false 4 6 := fun t => c16989 h t _x6 h8 _x18 _x17 _x15 _x4 _x8 _x1
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c16991 h t h10 h5 _x6 h8 _x18 _x17 _x32 _x40 h2 h7 _x15 _x4 h1)
  have h12 : ¬ p false 4 5 := fun t => c758 h h6 h0 h11 t _x17 _x18
  exact c16990 h h11 h12 _x6 h8 _x18 _x17 _x15 _x4 _x8 _x1
theorem c17000 (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 6 := fun t => c16999 h t _x6 _x18 _x17 _x40 _x15 _x4 _x8 _x1
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c16998 h t _x40 _x15 _x4 _x8 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 2 := fun t => c98 h _x4 t h4 h5 _x8 _x16
  have h9 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h4
  have h10 : ¬ p false 4 6 := fun t => c766 h h3 h0 h4 _x17 _x16 t
  have h11 : ¬ p false 2 4 := fun t => c852 h h3 h5 h4 t _x16 _x18
  have h12 : ¬ p false 4 5 := fun t => c770 h h3 h0 h4 t _x16 _x18
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c1024 h _x1 h8 h9 _x6 t h11 h12 h10)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h18 : ¬ p true 1 5 := fun t => c413 h h13 h7 t _x40 h16 h6
  have h19 : ¬ p true 1 2 := fun t => c391 h h14 h7 t h6 h16 _x40
  have h20 : ¬ p false 0 3 := fun t => c128 h _x4 t _x17 h4 h0 h15
  have h21 : ¬ p false 5 6 := fun t => c774 h h15 h0 h4 t _x18 _x16
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h24 : ¬ p true 3 5 := fun t => c695 h h2 h22 t _x40 h17 h6
  have h25 : ¬ p true 3 6 := fun t => c699 h h14 h22 t h6 h17 _x40
  have h26 : ¬ p true 2 3 := fun t => c679 h h14 h22 t h6 h16 _x40
  have h27 : ¬ p true 3 4 := fun t => c669 h h22 h13 h6 h23 _x40 t
  have h28 : ¬ p true 1 4 := fun t => c397 h h14 h7 t h17 h6 h23
  exact c1237 h h19 h28 h18 h1 h26 h27 h24 h25
theorem c17001 (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 5 := fun t => c758 h _x11 h0 _x13 t _x17 _x18
  exact c16990 h _x13 h1 _x6 _x16 _x18 _x17 _x15 _x4 _x8 _x1
theorem c17002 (_x26 : p true 0 5) (_x13 : ¬ p false 2 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 2 3 := fun t => c741 h _x27 _x26 _x40 _x37 t _x36
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c8818 h _x14 _x18 _x10 _x13 _x11 _x17 h0 t h3
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c685 h _x26 t _x37 h1 _x36 h5
  have h7 : ¬ p true 1 4 := fun t => c397 h _x26 _x22 t h1 _x36 h5
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  exact c128 h _x4 h8 _x17 _x14 h0 h9
theorem c17003 (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c16998 h t _x40 _x15 _x4 _x8 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 3 4 := fun t => c17000 h t _x6 _x18 _x17 _x40 _x15 _x4 _x8 _x1
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p false 4 6 := fun t => c16989 h t _x6 h7 _x18 _x17 _x15 _x4 _x8 _x1
  have h10 : ¬ p false 2 4 := fun t => c17001 h t h7 _x6 _x18 _x17 h1 _x15 _x4 _x8 _x1
  have h11 : ¬ p true 0 5 := fun t => c17002 h t h10 h8 h6 _x18 _x17 h1 _x40 h2 h3 h4 _x4 h5
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c592 h h12 _x4 t h1 _x18 _x17
  have h14 : ¬ p false 0 2 := fun t => c318 h h12 t h0 h1 _x18 _x17
  have h15 : ¬ p false 0 3 := fun t => c366 h h12 t _x18 h1 h0 h2
  exact c1030 h _x1 h14 h15 _x6 h13 h10 h7 h9
theorem c17004 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c16998 h t _x40 _x15 _x4 _x8 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c17003 h t _x18 _x17 _x40 _x15 _x4 _x8 _x1)
  have h5 : ¬ p false 1 4 := fun t => c16862 h _x18 t _x8 h4 h3 h2 _x4
  have h6 : ¬ p false 0 5 := fun t => c374 h h4 t h2 h0 _x8 _x18
  have h7 : ¬ p false 3 4 := fun t => c598 h h4 _x4 t _x17 h3 h1
  have h8 : ¬ p false 0 2 := fun t => c330 h h4 t h2 h3 _x8 _x18
  have h9 : ¬ p false 2 4 := fun t => c254 h h4 _x4 t h0 _x8 _x18
  have h10 : ¬ p false 4 5 := fun t => c602 h h4 _x4 t h3 _x8 _x18
  have h11 : ¬ p false 0 3 := fun t => c364 h h4 t _x17 h2 h0 h1
  exact c1036 h _x1 h8 h11 h6 h5 h9 h7 h10
theorem c17005 (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c17004 h t _x17 _x40 _x15 _x4 _x8 _x1
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c16998 h t _x40 _x15 _x4 _x8 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p false 0 2 := fun t => c98 h _x4 t h4 h5 _x8 _x16
  have h8 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h4
  have h9 : ¬ p false 4 6 := fun t => c766 h h3 h0 h4 _x17 _x16 t
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h11 : ¬ p false 2 4 := fun t => c16952 h t h3 h9 _x17 h1 h7 _x16 _x15 _x4 _x8 _x1
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c699 h h10 t h2 h6 h12 _x40
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c128 h _x4 h14 _x17 h4 h0 t
  have h16 : ¬ p false 4 5 := fun t => c108 h _x4 h14 _x8 h0 h4 t
  exact c1024 h _x1 h7 h8 _x6 h15 h11 h16 h9
theorem c17006 (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c17005 h t _x6 _x17 _x40 _x15 _x4 _x8 _x1
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 3 6 := fun t => c17004 h t _x17 _x40 _x15 _x4 _x8 _x1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c16998 h t _x40 _x15 _x4 _x8 _x1)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 h7 h0 _x13
  have h10 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 _x17
  have h11 : ¬ p false 4 6 := fun t => c810 h h5 _x8 _x17 h6 _x13 t
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h13 : ¬ p true 0 2 := fun t => c659 h h12 t h8 h4 h2 _x40
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c102 h _x4 h14 h6 _x17 _x8 t
  have h16 : ¬ p false 4 5 := fun t => c72 h _x4 h14 h0 _x8 _x17 t
  exact c1018 h _x1 h9 h10 _x6 h15 h1 h16 h11
theorem c17007 (_x26 : p true 0 5) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 0 2 := fun t => c659 h _x26 t h4 h3 h2 _x40
  have h6 : ¬ p true 0 3 := fun t => c699 h _x26 t h3 h4 h1 _x40
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h9 : ¬ p false 1 4 := fun t => c102 h _x4 h7 _x14 _x17 _x8 t
  have h10 : ¬ p false 4 5 := fun t => c72 h _x4 h7 h0 _x8 _x17 t
  have h11 : ¬ p false 5 6 := fun t => c320 h h8 h7 h0 _x11 t _x17
  exact c1813 h h9 _x13 _x16 h10 _x6 _x15 _x18 h11
theorem c17008 (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c17004 h t _x17 _x40 _x15 _x4 _x8 _x1
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c16998 h t _x40 _x15 _x4 _x8 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 1 3 := fun t => c16760 h _x8 h6 t _x17 h8 h4 _x4 h7
  have h10 : ¬ p false 3 4 := fun t => c17005 h t _x6 _x17 _x40 _x15 _x4 _x8 _x1
  have h11 : ¬ p false 2 4 := fun t => c17006 h t _x6 _x17 _x40 _x15 _x4 _x8 _x1
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c17007 h t h11 h10 _x6 h1 _x17 h3 _x40 h4 _x15 _x4 _x8
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c606 h h14 _x4 t h3 _x8 _x17
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p false 1 4 := fun t => c16742 h t h14 h6 h2 h16 h9 _x17 h8 h5 h4 _x4 h7
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c167 h h8 h7 h18 h12 t h2
  have h20 : ¬ p true 0 3 := fun t => c169 h t h7 h18 h12 h6 h2
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h23 : ¬ p false 4 5 := fun t => c108 h _x4 h22 _x8 h0 h4 t
  have h24 : ¬ p false 5 6 := fun t => c356 h h14 h22 h21 h0 h3 t
  exact c1813 h h17 h11 h10 h23 _x6 _x15 h1 h24
theorem c17009 (_x17 : p false 3 5) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c16998 h t _x40 _x15 _x4 _x8 _x1)
  have h2 : ¬ p true 2 5 := fun t => c16987 h t _x15 _x4 _x8 _x1
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 3 6 := fun t => c17004 h t _x17 _x40 _x15 _x4 _x8 _x1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c17008 h t _x17 _x40 _x15 _x4 _x8 _x1)
  have h11 : ¬ p false 3 4 := fun t => c598 h h10 _x4 t _x17 h4 h1
  have h12 : ¬ p false 0 2 := fun t => c334 h h10 t h3 _x17 _x8 h1
  have h13 : ¬ p false 2 4 := fun t => c478 h h10 _x4 t h3 h4 h1
  have h14 : ¬ p false 0 3 := fun t => c364 h h10 t _x17 h3 h0 h1
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h19 : ¬ p true 1 2 := fun t => c151 h h6 h7 t h5 h9 h15
  have h20 : ¬ p true 3 5 := fun t => c661 h h6 h16 h5 h9 t _x40
  have h21 : ¬ p true 1 4 := fun t => c173 h h16 h7 t h15 h9 h5
  have h22 : ¬ p true 0 5 := fun t => c659 h t h16 h5 h9 h15 _x40
  have h23 : ¬ p true 5 6 := fun t => c669 h h18 h16 h5 t _x40 h15
  have h24 : ¬ p true 1 6 := fun t => c185 h h16 h7 t h9 h15 h17
  have h25 : ¬ p true 1 3 := fun t => c163 h h6 h7 t h9 h5 h17
  exact c1340 h h19 h25 h21 h24 h22 h2 h20 h23
theorem c17010 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 3 5 := fun t => c17009 h t _x40 _x15 _x4 _x8 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 2 3 := fun t => c725 h h5 h4 _x40 h3 t h1
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c16998 h t _x40 _x15 _x4 _x8 _x1)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h11 : ¬ p false 0 2 := fun t => c98 h _x4 t h9 h10 _x8 _x16
  have h12 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h9
  have h13 : ¬ p false 2 4 := fun t => c852 h h8 h10 h9 t _x16 _x18
  have h14 : ¬ p false 4 5 := fun t => c770 h h8 h0 h9 t _x16 _x18
  have h15 : ¬ p false 4 6 := fun t => c850 h h8 h10 h9 h7 _x16 t
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c1024 h _x1 h11 h12 _x6 t h13 h14 h15)
  have h18 : ¬ p true 0 3 := fun t => c16831 h h1 h16 _x40 _x18 t _x8 h3 h5 h10 h9
  have h19 : ¬ p false 0 3 := fun t => c120 h _x4 t h7 h9 h10 h17
  exact c3 h h19 h18
theorem c17011 (_x13 : p false 2 4) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 3 5 := fun t => c17009 h t _x40 _x15 _x4 _x8 _x1
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p false 3 4 := fun t => c17010 h t _x18 _x6 _x40 _x15 _x4 _x8 _x1
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c16807 h t _x18 h7 h5 _x8 h4 h2 h1 h0 _x4
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : ¬ p true 2 3 := fun t => c725 h h2 h9 _x40 h4 t h5
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c16998 h t _x40 _x15 _x4 _x8 _x1)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p false 0 3 := fun t => c112 h _x4 t _x8 h1 h0 _x13
  have h15 : ¬ p false 0 5 := fun t => c136 h t _x4 _x13 h11 _x8 h1
  have h16 : ¬ p false 4 5 := fun t => c858 h h12 h1 t _x13 h11 _x18
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1018 h _x1 h14 h15 _x6 t h6 h16 h8)
  have h19 : ¬ p true 0 2 := fun t => c16831 h h5 t _x40 _x18 h17 _x8 h4 h2 h1 h0
  have h20 : ¬ p false 0 2 := fun t => c16800 h h11 _x18 t h7 h18 _x8 h4 h0 _x4 h13
  exact c2 h h20 h19
theorem c17012 (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 3 5 := fun t => c17009 h t _x40 _x15 _x4 _x8 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c16998 h t _x40 _x15 _x4 _x8 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p false 3 4 := fun t => c17010 h t _x18 _x6 _x40 _x15 _x4 _x8 _x1
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p false 2 4 := fun t => c17011 h t _x18 _x6 _x40 _x15 _x4 _x8 _x1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c695 h h1 t h3 _x40 h10 h6
  have h12 : ¬ p true 0 5 := fun t => c737 h h1 t h3 h8 h10 h6
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  exact c366 h h14 h13 _x18 h4 h0 h5
theorem c17013 (_x6 : ¬ p false 0 6) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 3 5 := fun t => c17009 h t _x40 _x15 _x4 _x8 _x1
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p true 1 3 := fun t => c6727 h h0 _x6 t
  have h9 : ¬ p true 2 3 := fun t => c725 h h7 h5 _x40 h1 t h4
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c17012 h t _x6 _x40 _x15 _x4 _x8 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c661 h h5 t h4 h12 h1 _x40
  have h14 : ¬ p true 1 4 := fun t => c519 h h7 h6 t _x40 h1 h12
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : ¬ p false 3 4 := fun t => c98 h _x4 h15 h2 h3 _x8 t
  have h18 : ¬ p false 0 3 := fun t => c120 h _x4 t h10 h2 h3 h16
  have h19 : ¬ p false 0 5 := fun t => c132 h t _x4 h16 _x8 h10 h2
  have h20 : ¬ p true 0 5 := fun t => c16804 h t h18 h12 h15 h17 h16 _x6 _x15 h8 h0 h7 h3 h2 _x4 h6
  exact c5 h h19 h20
theorem c17014 (_x18 : p false 3 6) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c16998 h t _x40 _x15 _x4 _x8 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c17013 h t _x40 _x15 _x4 _x8 _x1)
  have h4 : ¬ p false 4 5 := fun t => c484 h h3 _x4 t h2 h0 h1
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h6 : ¬ p false 2 4 := fun t => c478 h h3 _x4 t h2 h5 h1
  have h7 : ¬ p false 3 5 := fun t => c17009 h t _x40 _x15 _x4 _x8 _x1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 1 4 := fun t => c16862 h _x18 t _x8 h3 h5 h2 _x4
  have h11 : ¬ p false 0 5 := fun t => c374 h h3 t h2 h0 _x8 _x18
  have h12 : ¬ p false 0 2 := fun t => c330 h h3 t h2 h5 _x8 _x18
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : ¬ p true 2 3 := fun t => c57 h h14 h9 h13 _x40 h8 t
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c260 h h3 _x4 t h16 h0 h1
  have h18 : ¬ p false 0 3 := fun t => c358 h h3 t h16 h2 h5 h1
  exact c1036 h _x1 h12 h18 h11 h10 h6 h17 h4
theorem c17015 (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 3 5 := fun t => c17009 h t _x40 _x15 _x4 _x8 _x1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c17013 h t _x40 _x15 _x4 _x8 _x1)
  have h8 : ¬ p false 3 6 := fun t => c17014 h t _x40 _x15 _x4 _x8 _x1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c661 h h3 t h2 h9 h6 _x40
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c98 h _x4 h11 h0 h1 _x8 t
  have h13 : ¬ p false 1 4 := fun t => c16863 h h11 h12 t _x8 h7 h1 h0 _x4
  exact c16872 h h11 h12 _x15 h13 _x8 h7 h1 h0 _x4 h4
theorem c17016 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 5 := fun t => c17015 h t _x15 _x4 _x8 _x1
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h4 : ¬ p false 4 6 := fun t => c772 h _x8 h0 h3 h2 t _x18
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h3 h2
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c16987 h t _x15 _x4 _x8 _x1
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 0 2 := fun t => c98 h _x4 t h3 h9 _x8 _x16
  have h13 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h3
  have h14 : ¬ p false 1 6 := fun t => c770 h t h0 h3 h2 _x16 _x18
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c1129 h _x1 h12 h6 h13 h14 _x15 h4 t)
  have h18 : ¬ p true 1 3 := fun t => c10284 h h15 t
  have h19 : ¬ p false 2 4 := fun t => c756 h h9 h0 t _x16 _x18 h17
  have h20 : ¬ p false 1 4 := fun t => c774 h t h0 h3 h17 _x18 _x16
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h23 : ¬ p true 3 4 := fun t => c181 h h7 h11 h16 h10 h21 t
  have h24 : ¬ p true 1 5 := fun t => c493 h _x27 h15 t h22 h21 h10
  have h25 : ¬ p true 2 3 := fun t => c187 h h7 h11 h16 h5 h21 t
  have h26 : ¬ p true 5 6 := fun t => c397 h h15 h11 h22 h21 h10 t
  have h27 : ¬ p true 3 6 := fun t => c169 h h7 h11 h22 h21 h10 t
  exact c1687 h h18 h25 h23 h27 h24 h8 h1 h26
theorem c17017 (_x11 : ¬ p false 1 6) (_x37 : p true 3 4) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 5 := fun t => c17015 h t _x15 _x4 _x8 _x1
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h4 : ¬ p false 4 6 := fun t => c772 h _x8 h0 h3 h2 t _x18
  have h5 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h3 h2
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h12 : ¬ p true 2 3 := fun t => c179 h h9 h10 h11 h8 t _x37
  have h13 : ¬ p true 2 4 := fun t => c181 h h6 h10 h11 h8 t _x37
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : ¬ p false 0 2 := fun t => c84 h _x4 t h14 _x8 h7 h2
  have h17 : ¬ p false 0 5 := fun t => c136 h t _x4 h15 h14 _x8 h7
  have h18 : ¬ p false 5 6 := fun t => c760 h _x8 h0 h15 h2 t _x18
  exact c1129 h _x1 h16 h5 h17 _x11 _x15 h4 h18
theorem c17018 (_x13 : p false 2 4) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c758 h _x11 h0 _x13 _x19 t _x18
  have h2 : ¬ p false 2 3 := fun t => c858 h _x11 _x10 _x19 _x13 t _x18
  have h3 : ¬ p false 5 6 := fun t => c760 h _x8 h0 _x13 _x19 t _x18
  exact c1718 h _x3 h2 _x16 h1 _x6 _x15 _x20 h3
theorem c17019 (_x17 : p false 3 5) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 3 4 := fun t => c17016 h t _x18 h1 _x15 _x4 _x8 _x1
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h7 : ¬ p true 4 5 := fun t => c17015 h t _x15 _x4 _x8 _x1
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h10 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h9 h8
  have h11 : ¬ p false 4 6 := fun t => c772 h _x8 h0 h9 h8 t _x18
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c17017 h t h3 _x18 _x15 _x4 _x8 _x1)
  have h13 : ¬ p false 2 4 := fun t => c17018 h t h12 h2 h11 _x18 _x6 h10 h8 h6 _x15 _x8
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 1 3 := fun t => c159 h h1 h5 t h3 h14 h4
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h18 : ¬ p true 1 2 := fun t => c153 h h17 h5 t h4 h16 h3
  have h19 : ¬ p true 2 5 := fun t => c16987 h t _x15 _x4 _x8 _x1
  have h20 : ¬ p false 0 2 := fun t => c72 h _x4 t h0 _x8 _x17 h8
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c1030 h _x1 h20 h10 _x6 t h13 h2 h11)
  have h23 : ¬ p false 0 5 := fun t => c592 h t _x4 h22 h12 _x18 _x17
  have h24 : ¬ p false 2 3 := fun t => c842 h h12 h22 h8 h9 t _x18
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h27 : ¬ p true 3 5 := fun t => c737 h h1 h25 t h3 h14 h4
  have h28 : ¬ p true 1 4 := fun t => c171 h h1 h5 t h3 h26 h4
  exact c16735 h h26 h27 h7 h28 h19 h18 h3 h21 h25 h16 h15 h5
theorem c17020 (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h3 : ¬ p true 4 5 := fun t => c17015 h t _x15 _x4 _x8 _x1
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h2 h4
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : ¬ p false 4 6 := fun t => c772 h _x8 h0 h2 h4 t _x18
  have h11 : ¬ p false 3 4 := fun t => c17016 h t _x18 h1 _x15 _x4 _x8 _x1
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c17017 h t h12 _x18 _x15 _x4 _x8 _x1)
  have h14 : ¬ p false 2 4 := fun t => c17018 h t h13 h11 h10 _x18 _x6 h5 h4 h7 _x15 _x8
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p false 3 5 := fun t => c17019 h t _x18 _x6 _x15 _x4 _x8 _x1
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c737 h h1 t h17 h12 h15 h8
  have h19 : ¬ p true 5 6 := fun t => c697 h h9 h6 h17 t h8 h15
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h22 : ¬ p false 0 2 := fun t => c312 h h20 t h0 _x8 _x18 h21
  have h23 : ¬ p false 1 4 := fun t => c588 h h20 _x4 t _x8 _x18 h21
  exact c1030 h _x1 h22 h5 _x6 h23 h14 h11 h10
theorem c17021 (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1131 h _x1 _x2 _x3 _x5 _x11 _x15 _x18 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c1130 h _x1 _x2 _x3 _x5 _x11 _x15 _x18 t)
  exact c776 h _x8 h0 _x14 h2 h1 _x16
theorem c17022 (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c17021 h t _x5 _x2 _x16 _x18 _x3 _x14 _x15 _x8 _x1)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 1 3 := fun t => c10284 h h2 t
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c1127 h _x1 _x2 _x3 _x5 _x15 _x18 t _x21)
  have h13 : ¬ p false 3 5 := fun t => c766 h h1 h0 _x14 t _x16 h12
  have h14 : ¬ p false 2 3 := fun t => c794 h h1 _x8 t _x14 h7 h12
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : ¬ p true 2 4 := fun t => c697 h h9 h6 h15 h11 h8 t
  have h18 : ¬ p true 3 4 := fun t => c667 h h9 h4 h8 h11 h15 t
  have h19 : ¬ p true 1 5 := fun t => c293 h h4 h10 t h15 h5 h8
  have h20 : ¬ p true 1 2 := fun t => c271 h h2 h10 t h8 h5 h15
  have h21 : ¬ p true 4 6 := fun t => c727 h h2 h9 t h8 h16 h15
  have h22 : ¬ p true 1 6 := fun t => c309 h h4 h10 t h11 h15 h16
  exact c1287 h h20 h3 h19 h22 h17 h18 _x40 h21
theorem c17023 (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h3 : ¬ p true 4 5 := fun t => c17015 h t _x15 _x4 _x8 _x1
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h2 h4
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c16987 h t _x15 _x4 _x8 _x1
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 0 2 := fun t => c98 h _x4 t h2 h8 _x8 _x16
  have h13 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h2
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 1 3 := fun t => c10284 h h14 t
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c17021 h t h13 h12 _x16 _x18 h5 h2 _x15 _x8 _x1)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c17022 h t h13 h12 _x16 _x18 h5 h3 h2 _x15 _x8 _x1)
  have h18 : ¬ p false 2 4 := fun t => c802 h h16 _x8 _x16 t h2 h17
  have h19 : ¬ p false 4 6 := fun t => c776 h _x8 h0 h2 h17 t _x16
  have h20 : ¬ p false 2 3 := fun t => c742 h h16 h0 t _x16 h4 h17
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h24 : ¬ p true 1 4 := fun t => c169 h h6 h11 t h21 h9 h1
  have h25 : ¬ p true 3 5 := fun t => c713 h h14 h10 h21 h9 h1 t
  have h26 : ¬ p true 1 2 := fun t => c149 h h6 h11 t h21 h22 h1
  have h27 : ¬ p true 5 6 := fun t => c673 h h14 h6 h23 h21 h22 t
  have h28 : ¬ p true 1 6 := fun t => c183 h h10 h11 t h1 h23 h21
  exact c1337 h h26 h15 h24 h28 h7 h25 h3 h27
theorem c17024 (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c17023 h t _x18 _x15 _x4 _x8 _x1
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h4 : ¬ p true 4 5 := fun t => c17015 h t _x15 _x4 _x8 _x1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h3 h5
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h13 : ¬ p true 2 4 := fun t => c181 h h7 h11 h12 h9 t h2
  have h14 : ¬ p true 2 3 := fun t => c179 h h10 h11 h12 h9 t h2
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 0 2 := fun t => c84 h _x4 t h16 _x8 h8 h5
  have h18 : ¬ p false 0 5 := fun t => c136 h t _x4 h15 h16 _x8 h8
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c1130 h _x1 h17 h6 h18 _x11 _x15 _x18 t)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c1131 h _x1 h17 h6 h18 _x11 _x15 _x18 t)
  exact c792 h h8 _x8 h16 h15 h20 h19
theorem c17025 (_x2 : p false 0 2) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 _x14 _x19
  have h2 : ¬ p false 3 5 := fun t => c72 h _x4 _x2 h0 _x8 t _x19
  have h3 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t _x8 _x10 _x19
  have h4 : ¬ p false 5 6 := fun t => c440 h _x4 _x2 h0 _x11 t _x19
  have h5 : ¬ p false 4 6 := fun t => c452 h _x4 _x2 _x14 _x10 _x11 t
  exact c1718 h h1 h3 _x16 h2 _x6 _x15 h5 h4
theorem c17026 (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 3 5 := fun t => c810 h _x11 _x8 t _x14 _x13 _x20
  have h1 : ¬ p false 2 3 := fun t => c794 h _x11 _x8 t _x14 _x19 _x20
  exact c972 h _x1 _x2 _x5 _x6 h1 _x16 h0 _x18
theorem c17027 (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 1 4 := fun t => c173 h h4 h2 t h0 h3 h1
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : ¬ p true 1 2 := fun t => c151 h h6 h2 t h1 h3 h0
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : ¬ p true 1 3 := fun t => c10284 h h9 t
  have h11 : ¬ p false 4 6 := fun t => c17026 h t _x5 _x13 _x2 _x11 _x16 _x18 _x6 h8 _x14 _x8 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c1127 h _x1 _x2 _x3 _x5 _x15 _x18 h11 t)
  have h14 : ¬ p true 3 5 := fun t => c663 h h9 h4 h1 h12 h0 t
  have h15 : ¬ p true 2 3 := fun t => c16735 h t h14 _x40 h5 _x35 h7 h0 h4 h9 h12 h10 h2
  have h16 : ¬ p false 2 3 := fun t => c790 h _x11 _x8 t _x13 h8 h13
  exact c12 h h16 h15
theorem c17028 (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c17020 h t _x6 _x15 _x4 _x8 _x1
  have h2 : ¬ p false 3 4 := fun t => c17023 h t h1 _x15 _x4 _x8 _x1
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h9 : ¬ p true 4 5 := fun t => c17015 h t _x15 _x4 _x8 _x1
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c17024 h t h1 _x15 _x4 _x8 _x1)
  have h12 : ¬ p false 0 2 := fun t => c17025 h t h11 h2 _x6 h10 h8 h7 _x15 _x4 _x8
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c173 h h13 h5 t h3 h6 h4
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h8 h10
  have h17 : ¬ p true 2 5 := fun t => c16987 h t _x15 _x4 _x8 _x1
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c17027 h t _x13 h12 h11 h2 h1 _x6 h16 h9 h17 h8 _x15 _x8 _x1)
  have h19 : ¬ p false 2 3 := fun t => c132 h h18 _x4 h15 _x8 t h8
  have h20 : ¬ p false 3 5 := fun t => c134 h h18 _x4 _x13 h0 _x8 t
  exact c2090 h h11 h16 _x13 h19 h2 h20 h18 h15 h0 _x4 h8
theorem c17029 (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x36 : p true 2 6) : False := by
  have h0 : ¬ p true 5 6 := fun t => c637 h _x26 _x23 _x34 _x37 _x39 t
  exact c16740 h _x26 h0 _x30 _x32 _x24 _x28 _x34 _x37 _x36 _x39 _x29 _x27
theorem c17030 (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h2 : ¬ p true 4 5 := fun t => c17015 h t _x15 _x4 _x8 _x1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h1 h3
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c16987 h t _x15 _x4 _x8 _x1
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p false 3 6 := fun t => c17020 h t _x6 _x15 _x4 _x8 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p false 3 4 := fun t => c17023 h t h12 _x15 _x4 _x8 _x1
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c151 h h9 h10 t h8 h13 h15
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c17024 h t h12 _x15 _x4 _x8 _x1)
  have h18 : ¬ p false 0 2 := fun t => c17025 h t h17 h14 _x6 h3 h1 h7 _x15 _x4 _x8
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h20 : ¬ p true 1 4 := fun t => c173 h h19 h10 t h15 h13 h8
  have h21 : ¬ p false 2 4 := fun t => c17028 h t _x6 _x15 _x4 _x8 _x1
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : ¬ p true 1 3 := fun t => c159 h h11 h10 t h15 h22 h8
  have h24 : ¬ p true 1 6 := fun t => c185 h h19 h10 t h13 h15 h22
  have h25 : ¬ p true 0 5 := fun t => c17029 h t h24 h23 h22 h20 h19 h16 h15 h13 h11 h5 h8
  have h26 : p true 3 5 := Classical.byContradiction (fun t => c1341 h h16 h23 h20 h24 h25 h6 t h2)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c1339 h h16 h23 h20 h24 h25 h6 h2 t)
  exact c697 h h9 h5 h26 h27 h8 h22
theorem c17031 (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16925 h t _x15 _x4 _x8 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16973 h t _x15 _x4 _x8 _x1)
  have h3 : ¬ p true 4 5 := fun t => c17015 h t _x15 _x4 _x8 _x1
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c17030 h t _x15 _x4 _x8 _x1)
  have h6 : ¬ p false 1 6 := fun t => c484 h h5 _x4 h4 h2 h0 t
  have h7 : ¬ p false 3 6 := fun t => c602 h h5 _x4 h4 h1 _x8 t
  exact c17024 h h6 h7 _x15 _x4 _x8 _x1
theorem c17032 (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  exact c16397 h _x32 _x40 _x28 _x23 _x36 _x30 _x26 _x34 _x41 _x27 _x31 h0 _x22
theorem c17033 (_x2 : p false 0 2) (_x40 : p true 4 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 1 2 := fun t => c485 h h1 h2 _x40 h3 t _x32
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 2 6 := fun t => c421 h h2 h5 _x32 t h3 _x40
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p true 2 4 := fun t => c479 h h1 h2 t h3 h7 _x32
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h11 : ¬ p false 1 4 := fun t => c222 h _x4 _x2 h10 _x18 _x8 t
  have h12 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : ¬ p true 0 2 := fun t => c455 h h1 t h3 _x40 h13 _x32
  have h16 : ¬ p true 0 5 := fun t => c17032 h t h15 h14 h13 h4 h6 _x40 h8 h7 _x32 h1 h5
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 3 5 := fun t => c134 h h17 _x4 h9 h0 _x8 t
  have h19 : ¬ p true 1 3 := fun t => c6727 h h18 _x6 t
  exact c16407 h _x18 h18 h14 h1 _x10 h19 h10 _x14 _x4 _x1
theorem c17034 (_x40 : p true 4 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 2 4 := fun t => c479 h h0 h1 t h2 h3 _x32
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 2 := fun t => c17033 h t _x40 _x10 _x14 _x32 _x6 _x18 _x4 _x8 _x1
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c425 h h9 h7 _x32 t _x40 h2
  have h11 : ¬ p true 1 4 := fun t => c455 h h0 h9 h2 _x40 t _x32
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c16392 h _x18 t h12 _x10 _x8 h6 _x14 _x4 _x1)
  exact c16394 h h13 _x18 h14 h5 _x10 _x8 h6 _x14 _x4 _x1
theorem c17035 (_x2 : p false 0 2) (_x19 : p false 4 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h3 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h4 : ¬ p false 3 5 := fun t => c660 h _x4 _x2 h2 _x18 t _x19
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h6 : ¬ p true 1 3 := fun t => c6727 h h4 _x6 t
  exact c16407 h _x18 h4 h5 h1 _x10 h6 h2 _x14 _x4 _x1
theorem c17036 (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p true 4 5 := fun t => c17034 h t _x10 _x14 _x32 _x6 _x18 _x4 _x8 _x1
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c17035 h t h6 _x10 _x14 _x6 _x18 _x4 _x8 _x1
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c453 h h3 h8 h1 h4 _x32 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c16392 h _x18 t h10 _x10 _x8 h2 _x14 _x4 _x1)
  exact c784 h _x8 h0 h2 h10 h6 h11
theorem c17037 (_x2 : p false 0 2) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c17036 h t _x14 _x32 _x6 _x18 _x4 _x8 _x1)
  have h6 : ¬ p false 4 5 := fun t => c778 h h5 h0 h4 _x18 _x16 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c485 h h1 h2 h7 h3 t _x32
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 2 6 := fun t => c421 h h2 h9 _x32 t h3 h7
  have h11 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 h0 h5 t _x16
  have h12 : ¬ p false 1 4 := fun t => c222 h _x4 _x2 h4 _x18 _x8 t
  have h13 : ¬ p false 0 5 := fun t => c342 h t _x2 h4 _x18 _x8 h5
  have h14 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h16 : ¬ p true 1 3 := fun t => c6727 h h11 _x6 t
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h20 : ¬ p true 3 4 := fun t => c16468 h _x18 t h14 h1 h5 _x8 h4 h3 _x4 _x1
  have h21 : ¬ p true 0 3 := fun t => c545 h t h9 _x32 h19 h7 h15
  have h22 : ¬ p true 0 2 := fun t => c455 h h1 t h3 h7 h17 _x32
  have h23 : ¬ p true 2 4 := fun t => c497 h h1 h18 h3 t h17 _x32
  exact c16396 h h20 h21 h8 h22 h10 h17 h18 h23 h19 h16 h9
theorem c17038 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c17036 h t _x14 _x32 _x6 _x18 _x4 _x8 _x1)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 4 5 := fun t => c778 h h1 h0 h4 _x18 _x16 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p false 0 2 := fun t => c17037 h t _x16 _x14 _x32 _x6 _x18 _x4 _x8 _x1
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c425 h h9 h5 _x32 t h7 h2
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c782 h h1 h0 h4 h11 _x16 t
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c16430 h _x18 h11 h3 h1 t h4 _x14 _x4 _x1)
  exact c6727 h h12 _x6 h13
theorem c17039 (_x14 : ¬ p false 2 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c17036 h t _x14 _x32 _x6 _x18 _x4 _x8 _x1)
  have h5 : ¬ p false 3 4 := fun t => c17038 h t _x14 _x32 _x6 _x18 _x4 _x8 _x1
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c16468 h _x18 h6 t h1 h4 _x8 h2 h3 _x4 _x1)
  have h8 : ¬ p false 0 5 := fun t => c488 h t _x4 h7 h2 h0 h4
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c16430 h _x18 h7 h1 h4 t h2 _x14 _x4 _x1)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  exact c10284 h h10 h9
theorem c17040 (_x16 : p false 3 4) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h4 : ¬ p false 1 4 := fun t => c222 h _x4 _x2 h3 _x18 _x8 t
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 5 := fun t => c720 h t _x4 _x16 _x18 h3 _x14
  have h9 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 _x14 t _x18 _x16
  have h10 : ¬ p true 2 6 := fun t => c16916 h _x27 _x2 _x16 _x14 h5 _x31 t _x4 _x8 _x1
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h13 : ¬ p true 1 3 := fun t => c10284 h h11 t
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16561 h _x32 h12 h7 _x31 h5 t h11 h10 _x40 h2 _x27 h13)
  have h15 : ¬ p true 3 6 := fun t => c535 h h6 h7 _x31 h12 t h14
  have h16 : ¬ p true 3 5 := fun t => c547 h h6 h7 _x32 h12 t h14
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c16567 h _x32 t h5 h14 h11 h10 _x40 h2 _x27 h13 _x31 h7)
  have h18 : ¬ p true 1 2 := fun t => c13523 h h12 _x40 h17 _x31 h7 _x32 _x27 h13 t
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c16569 h _x32 t h18 h17 h16 h15 h14 h10 _x40 _x27 h13 _x31)
  exact c425 h h17 h7 _x32 h2 _x40 h19
theorem c17041 (_x2 : p false 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17039 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 1 4 := fun t => c222 h _x4 _x2 h3 _x18 _x8 t
  have h7 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h10 : ¬ p false 3 4 := fun t => c17040 h t _x2 _x40 _x31 h1 _x32 h2 _x18 _x4 _x8 _x1
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c16920 h _x6 _x2 h10 h1 h6 _x31 t _x4 _x8 _x1
  have h13 : ¬ p true 3 5 := fun t => c599 h h2 h4 h11 t _x31 _x32
  have h14 : ¬ p true 3 6 := fun t => c531 h h2 h5 _x31 _x40 h11 t
  have h15 : ¬ p true 0 3 := fun t => c567 h h2 t h11 _x40 _x31 _x32
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h18 : ¬ p true 1 3 := fun t => c16657 h h17 h3 h2 _x8 t h1 _x4 h5
  have h19 : ¬ p false 0 5 := fun t => c16575 h _x2 h11 t h12 _x40 h9 _x18 h2 h16 h18 _x31 h1 _x4 h5
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c16566 h h15 _x32 h5 t h8 h13 h14 h20 h12 _x40 h9 h2 h18 _x31)
  have h22 : ¬ p true 2 5 := fun t => c425 h h21 h5 _x32 h9 _x40 t
  have h23 : ¬ p true 1 2 := fun t => c435 h h2 h21 t _x31 _x40 h9
  exact c16569 h _x32 h22 h23 h21 h13 h14 h11 h12 _x40 h2 h18 _x31
theorem c17042 (_x20 : p false 4 6) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17039 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h3 : ¬ p false 0 5 := fun t => c720 h t _x4 _x16 _x18 h2 h1
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p false 0 2 := fun t => c17041 h t _x40 h6 _x32 _x6 _x18 _x4 _x8 _x1
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h2 _x20
  have h11 : ¬ p false 4 5 := fun t => c772 h _x8 h0 h1 t _x20 _x18
  have h12 : ¬ p false 5 6 := fun t => c776 h _x8 h0 h1 t _x20 _x16
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c1078 h _x1 h7 h10 _x6 _x10 t h11 h12)
  have h15 : ¬ p true 3 4 := fun t => c567 h h8 h13 t _x40 h6 _x32
  have h16 : ¬ p false 1 4 := fun t => c812 h t _x8 h14 h1 h2 _x20
  have h17 : ¬ p true 1 4 := fun t => c16552 h h15 _x40 h13 t _x20 _x18 h8 h14 h5 h6 h1 _x4 h9
  exact c9 h h16 h17
theorem c17043 (_x37 : ¬ p true 3 4) (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 2 := fun t => c435 h _x27 _x23 t _x31 _x40 _x41
  have h1 : ¬ p false 1 4 := fun t => c16563 h t h0 _x23 _x37 _x36 _x40 _x41 _x18 _x15 _x17 _x29 _x31 _x14 _x4 _x22
  have h2 : ¬ p true 1 4 := fun t => c16560 h _x34 h0 _x22 _x35 t _x37 _x36 _x40 _x41 _x27 _x29 _x31
  exact c9 h h1 h2
theorem c17044 (_x37 : p true 3 4) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : ¬ p true 2 6 := fun t => c461 h h0 _x23 t _x32 _x31 _x40
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 3 5 := fun t => c599 h _x27 h0 _x37 t _x31 _x32
  have h4 : ¬ p true 3 6 := fun t => c531 h _x27 h2 _x31 _x40 _x37 t
  exact c16569 h _x32 _x35 _x28 _x23 h3 h4 _x37 h1 _x40 _x27 _x29 _x31
theorem c17045 (_x16 : p false 3 4) (_x40 : p true 4 5) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : ¬ p false 0 2 := fun t => c17041 h t _x40 h1 _x32 _x6 _x18 _x4 _x8 _x1
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c461 h h2 h4 t _x32 h1 _x40
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 2 4 := fun t => c447 h h6 h4 t _x40 h1 _x32
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c17039 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 0 5 := fun t => c720 h t _x4 _x16 _x18 h9 h8
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c10284 h h12 t
  have h14 : ¬ p false 4 6 := fun t => c17042 h t _x16 _x40 _x10 _x32 _x6 _x18 _x4 _x8 _x1
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c425 h h4 h10 _x32 h15 _x40 t
  have h17 : ¬ p true 1 2 := fun t => c435 h h6 h4 t h1 _x40 h15
  have h18 : ¬ p true 3 4 := fun t => c17044 h t h17 h16 h13 h4 _x40 h1 _x32 h6 _x1
  have h19 : ¬ p true 1 4 := fun t => c16560 h h7 h17 h10 h16 t h18 h5 _x40 h15 h6 h13 h1
  have h20 : ¬ p false 3 5 := fun t => c17043 h h18 t h16 h15 h13 h5 h7 h4 _x40 h1 h8 h6 _x18 h9 _x4 h10
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : ¬ p false 4 5 := fun t => c820 h h21 _x8 _x18 h9 h8 t
  have h23 : ¬ p false 5 6 := fun t => c774 h h21 h0 h8 t _x18 _x16
  have h24 : ¬ p false 0 3 := fun t => c248 h _x4 t _x18 h9 h0 h21
  exact c1078 h _x1 h3 h24 _x6 _x10 h20 h22 h23
theorem c17046 (_x40 : p true 4 5) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17039 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : ¬ p false 0 2 := fun t => c17041 h t _x40 h1 _x32 _x6 _x18 _x4 _x8 _x1
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c447 h h3 h7 t _x40 h1 _x32
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c17045 h t _x40 _x10 _x32 _x6 _x18 _x4 _x8 _x1
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c599 h h3 h5 h11 t h1 _x32
  have h13 : ¬ p true 0 3 := fun t => c567 h h3 t h11 _x40 h1 _x32
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 0 5 := fun t => c134 h t _x4 h9 h0 _x8 h14
  have h17 : ¬ p false 1 4 := fun t => c128 h _x4 h15 h14 h2 h0 t
  have h18 : ¬ p false 4 6 := fun t => c228 h _x4 h15 _x8 h0 h4 t
  have h19 : ¬ p false 4 5 := fun t => c108 h _x4 h15 _x8 h0 h2 t
  exact c1023 h _x1 h6 h16 _x6 h17 h10 h19 h18
theorem c17047 (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x32 : p true 1 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x4 : p false 0 4) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : ¬ p false 0 2 := fun t => c660 h _x4 t _x15 _x18 h0 _x19
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h4 : ¬ p true 3 4 := fun t => c569 h _x26 _x24 t _x41 _x32 _x31
  exact c16577 h h4 _x35 _x38 h2 _x30 _x19 _x41 _x18 _x15 h3 _x31 _x14 _x4
theorem c17048 (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17039 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p true 4 5 := fun t => c17046 h t _x10 _x32 _x6 _x18 _x4 _x8 _x1
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h1 h6
  have h8 : ¬ p false 4 6 := fun t => c772 h _x8 h0 h1 h6 t _x18
  have h9 : ¬ p false 1 4 := fun t => c820 h t _x8 _x18 h2 h1 h6
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h13 : ¬ p true 3 5 := fun t => c573 h h3 h10 t h4 _x32 h11
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c660 h _x4 t h2 _x18 h14 h6
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c453 h h3 h16 t h4 _x32 h11
  have h18 : ¬ p true 0 5 := fun t => c17047 h t h17 h13 h12 h11 h10 h6 h4 h1 _x32 _x18 h2 _x4
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c138 h h19 _x4 t _x8 h0 h1
  have h21 : ¬ p false 2 4 := fun t => c134 h h19 _x4 t h0 _x8 h14
  exact c1030 h _x1 h15 h7 _x6 h9 h21 h20 h8
theorem c17049 (_x2 : p false 0 2) (_x40 : p true 4 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c17048 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17039 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 4 := fun t => c98 h _x4 _x2 h2 h1 _x8 t
  have h7 : ¬ p false 1 4 := fun t => c222 h _x4 _x2 h4 _x18 _x8 t
  have h8 : ¬ p false 0 5 := fun t => c342 h t _x2 h4 _x18 _x8 h1
  have h9 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h13 : ¬ p true 2 5 := fun t => c16468 h _x18 h10 h9 h3 h1 _x8 h4 t _x4 _x1
  have h14 : ¬ p true 3 5 := fun t => c617 h h3 h12 t h10 h11 _x32
  have h15 : ¬ p true 3 6 := fun t => c539 h h12 h5 _x32 t h10 _x40
  have h16 : ¬ p true 1 3 := fun t => c10284 h h12 t
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h18 : ¬ p false 4 5 := fun t => c660 h _x4 _x2 h4 _x18 h17 t
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c1018 h _x1 t h8 _x6 h7 h6 h18 h9)
  have h20 : ¬ p false 2 4 := fun t => c112 h _x4 h19 _x8 h1 h2 t
  have h21 : ¬ p false 5 6 := fun t => c316 h h19 _x2 h0 h1 t _x18
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h24 : ¬ p true 1 2 := fun t => c15101 h h21 h18 h20 h22 h19 h3 h11 h10 h16 t
  have h25 : ¬ p true 2 6 := fun t => c419 h h12 h5 _x32 t h22 _x40
  have h26 : ¬ p true 0 3 := fun t => c565 h h12 t h10 h11 _x32 h23
  have h27 : ¬ p true 0 2 := fun t => c445 h h12 t h22 h11 _x32 h23
  exact c1449 h h27 h24 h13 h25 h26 h16 h14 h15
theorem c17050 (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c17048 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17039 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 h4 h0 h1
  have h7 : ¬ p false 3 4 := fun t => c808 h h1 _x8 t _x20 h4 h2
  have h8 : ¬ p false 4 5 := fun t => c772 h _x8 h0 h2 t _x20 _x18
  have h9 : ¬ p false 2 4 := fun t => c822 h h1 _x8 _x18 _x20 t h2
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c1026 h _x1 _x2 h6 _x6 t h9 h7 h8)
  have h13 : ¬ p true 1 3 := fun t => c10284 h h10 t
  have h14 : ¬ p false 3 5 := fun t => c768 h h12 h0 h2 t _x18 _x20
  have h15 : ¬ p true 3 5 := fun t => c16832 h _x20 _x18 h12 h11 h4 h13 t h3 h1 h2 _x4 h5
  exact c17 h h14 h15
theorem c17051 (_x16 : p false 3 4) (_x40 : p true 4 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 0 2 := fun t => c17049 h t _x40 _x32 _x6 _x18 _x4 _x8 _x1
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 4 6 := fun t => c17050 h t h2 _x32 _x6 _x18 _x4 _x8 _x1
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c425 h h3 h1 _x32 h5 _x40 t
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c17048 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c17039 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h10 : ¬ p false 0 5 := fun t => c720 h t _x4 _x16 _x18 h9 h8
  have h11 : ¬ p false 1 4 := fun t => c840 h h7 t _x16 _x18 h9 h8
  have h12 : ¬ p false 4 5 := fun t => c778 h h7 h0 h9 _x18 _x16 t
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c1024 h _x1 h2 h10 _x6 h11 t h12 h4)
  have h16 : ¬ p true 1 3 := fun t => c10284 h h13 t
  have h17 : ¬ p true 1 2 := fun t => c439 h h13 h3 t _x32 h5 _x40
  have h18 : ¬ p true 2 6 := fun t => c459 h h13 h3 t _x32 h14 _x40
  have h19 : ¬ p false 5 6 := fun t => c804 h h7 _x8 _x16 h15 h9 t
  have h20 : ¬ p false 0 3 := fun t => c112 h _x4 t _x8 h7 h8 h15
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : ¬ p true 3 6 := fun t => c521 h h22 h1 h14 _x40 h21 t
  have h24 : ¬ p true 2 4 := fun t => c445 h h13 h3 t h14 _x32 h21
  have h25 : ¬ p true 3 4 := fun t => c549 h h22 h1 _x32 h21 _x40 t
  have h26 : ¬ p true 3 5 := fun t => c545 h h22 h1 _x32 h5 _x40 t
  exact c1437 h h17 h24 h6 h18 h16 h25 h26 h23
theorem c17052 (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c1023 h _x1 _x2 _x5 _x6 t _x16 _x19 _x20)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c1022 h _x1 _x2 _x5 _x6 t _x16 _x19 _x20)
  exact c832 h _x10 h0 h1 _x15 _x18 _x17
theorem c17053 (_x19 : p false 4 5) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h2 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 _x14 _x19
  have h3 : ¬ p false 2 4 := fun t => c818 h _x10 _x8 _x18 h1 t _x19
  have h4 : ¬ p false 1 4 := fun t => c820 h t _x8 _x18 h1 _x14 _x19
  exact c15248 h _x12 _x16 h4 _x19 _x10 h3 _x1 _x2 h1 h2 _x8
theorem c17054 (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p false 3 5 := fun t => c17052 h _x19 t _x5 _x16 _x20 _x2 _x10 _x6 _x18 _x15 _x1
  have h5 : ¬ p true 3 5 := fun t => c543 h h3 h2 _x32 h1 h0 t
  exact c17 h h4 h5
theorem c17055 (_x40 : p true 4 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c17048 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17039 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 2 := fun t => c17049 h t _x40 _x32 _x6 _x18 _x4 _x8 _x1
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p false 4 6 := fun t => c17050 h t h5 _x32 _x6 _x18 _x4 _x8 _x1
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c17051 h t _x40 _x32 _x6 _x18 _x4 _x8 _x1
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c189 h h6 h4 _x32 h8 h10 t
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c17053 h t h12 h9 h5 h1 h2 _x18 _x4 _x8 _x1
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c17054 h t h13 h9 h7 h5 h1 _x32 _x6 _x18 h3 _x1)
  have h15 : ¬ p false 2 4 := fun t => c136 h h14 _x4 t h12 _x8 h1
  have h16 : ¬ p false 1 4 := fun t => c132 h h14 _x4 t _x8 h12 h2
  have h17 : ¬ p false 0 3 := fun t => c368 h h14 t _x18 h3 h0 h1
  exact c1030 h _x1 h5 h17 _x6 h16 h15 h9 h7
theorem c17056 (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17039 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c17048 h t _x32 _x6 _x18 _x4 _x8 _x1)
  have h4 : ¬ p true 4 5 := fun t => c17055 h t _x32 _x6 _x18 _x4 _x8 _x1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h2 h5
  have h7 : ¬ p false 3 4 := fun t => c778 h h3 h0 h1 _x18 t h5
  have h8 : ¬ p false 2 4 := fun t => c818 h h3 _x8 _x18 h1 t h5
  have h9 : ¬ p false 4 6 := fun t => c772 h _x8 h0 h2 h5 t _x18
  have h10 : ¬ p false 1 4 := fun t => c820 h t _x8 _x18 h1 h2 h5
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c1020 h _x1 h6 t _x6 h10 h8 h7 h9)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c16849 h _x6 h6 t h9 _x18 h10 h7 h1 _x8 h3 _x1)
  exact c342 h h11 h12 h1 _x18 _x8 h3
theorem c17057 (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 3 4 := fun t => c218 h _x4 _x2 h6 h4 _x8 t
  have h9 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : ¬ p true 3 5 := fun t => c527 h h5 h7 h2 t h10 h11
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c16398 h _x18 h13 h9 h5 _x10 t h6 _x14 _x4 _x1)
  exact c16503 h h13 h9 h5 _x10 h14 h6 h1 _x4 _x1
theorem c17058 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c17057 h t _x14 _x10 _x6 _x18 _x4 _x8 _x1
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h8 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h7 _x20
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c16392 h _x18 t _x20 _x10 _x8 h7 _x14 _x4 _x1)
  have h10 : ¬ p false 2 4 := fun t => c16387 h t _x18 h9 h5 _x20 _x10 _x8 _x14 _x4 _x1
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h12 : ¬ p true 2 6 := fun t => c16884 h _x40 h9 _x18 h6 _x14 _x10 t _x4 _x8 _x1
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h14 : ¬ p true 1 3 := fun t => c97 h h11 h2 h13 _x40 h3 t
  exact c16388 h _x18 h4 h9 h5 h12 _x20 h6 _x10 h14 h7 _x14 _x4 _x1
theorem c17059 (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p false 0 2 := fun t => c17057 h t _x14 _x10 _x6 _x18 _x4 _x8 _x1
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c17058 h t _x14 _x40 _x10 _x6 _x18 _x4 _x8 _x1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c451 h h2 h7 h5 h1 t h9
  have h11 : ¬ p true 2 4 := fun t => c407 h h2 h4 h1 h5 t h9
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : ¬ p false 0 3 := fun t => c248 h _x4 t _x18 h3 h0 h12
  have h15 : ¬ p false 3 5 := fun t => c16394 h h12 _x18 t h13 _x10 _x8 h3 _x14 _x4 _x1
  exact c16391 h h13 h6 _x18 h15 h14 _x10 _x8 _x14 _x4 _x1
theorem c17060 (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c776 h _x8 h0 _x14 t _x20 _x16
  have h2 : ¬ p false 3 5 := fun t => c766 h _x11 h0 _x14 t _x16 _x20
  exact c1078 h _x1 _x2 _x3 _x6 _x10 h2 _x19 h1
theorem c17061 (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 2 4 := fun t => c810 h _x11 _x8 _x17 _x14 t _x20
  have h1 : ¬ p false 1 4 := fun t => c812 h t _x8 _x17 _x14 _x15 _x20
  exact c1031 h _x1 _x2 _x3 _x6 h1 h0 _x16 _x19
theorem c17062 (_x20 : p false 4 6) (_x40 : p true 4 5) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17059 h t _x40 _x10 _x6 _x18 _x4 _x8 _x1)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h6 _x20
  have h10 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 _x8 _x18 _x20
  have h11 : ¬ p false 4 5 := fun t => c772 h _x8 h0 h1 t _x20 _x18
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h14 : ¬ p false 3 4 := fun t => c17060 h t h11 h10 h9 _x20 h1 _x10 h4 _x6 _x8 _x1
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c69 h h13 h8 h2 _x40 h15 t
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 3 5 := fun t => c17061 h t h14 h11 h10 h9 _x20 h1 h4 _x6 h6 _x8 _x1
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c1078 h _x1 h10 h9 _x6 _x10 h18 h11 t)
  have h21 : ¬ p true 4 6 := fun t => c527 h h5 h8 h2 h19 h15 t
  have h22 : ¬ p true 2 4 := fun t => c65 h h13 h8 h2 h19 h15 t
  have h23 : ¬ p false 1 4 := fun t => c796 h t _x8 h17 h1 h20 _x20
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h25 : ¬ p true 2 5 := fun t => c53 h h13 h8 h24 h15 h19 t
  have h26 : ¬ p true 5 6 := fun t => c563 h h5 h12 h15 h24 h2 t
  exact c5590 h h7 h25 h26 h24 h5 h22 h2 h21 h15 h13 h19
theorem c17063 (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 1 4 := fun t => c222 h _x4 _x2 h5 _x18 _x8 t
  have h8 : ¬ p false 3 4 := fun t => c218 h _x4 _x2 h5 h3 _x8 t
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : ¬ p true 2 6 := fun t => c16920 h _x6 _x2 h8 _x14 h7 _x31 t _x4 _x8 _x1
  have h12 : ¬ p true 3 6 := fun t => c531 h h4 h6 _x31 _x40 h10 t
  have h13 : ¬ p true 3 5 := fun t => c527 h h4 h6 _x31 t h10 h1
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c660 h _x4 _x2 h5 _x18 h14 t
  have h16 : ¬ p false 0 5 := fun t => c318 h t _x2 h0 h3 _x18 h14
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c1018 h _x1 t h16 _x6 h7 h8 h15 _x20)
  have h19 : ¬ p true 1 3 := fun t => c10284 h h17 t
  have h20 : ¬ p false 2 4 := fun t => c232 h _x4 h18 _x8 h3 h5 t
  have h21 : ¬ p false 5 6 := fun t => c336 h h18 _x2 _x14 t h3 _x8
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h24 : ¬ p true 1 2 := fun t => c15101 h h21 h15 h20 h22 h18 h4 h9 h10 h19 t
  have h25 : ¬ p true 2 5 := fun t => c407 h h4 h6 _x31 t h22 h1
  have h26 : ¬ p true 0 2 := fun t => c417 h t h6 _x31 h23 h1 h22
  have h27 : ¬ p true 0 3 := fun t => c537 h t h6 _x31 h23 h1 h10
  exact c1449 h h26 h24 h25 h11 h27 h19 h13 h12
theorem c17064 (_x17 : p false 3 5) (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x11 : p false 1 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c720 h t _x4 _x16 _x18 _x15 _x14
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c10284 h h2 t
  have h4 : ¬ p false 4 5 := fun t => c770 h _x11 h0 _x14 t _x16 _x18
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p true 1 2 := fun t => c435 h h6 h7 t _x31 _x40 h5
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 2 6 := fun t => c413 h h7 h9 _x31 _x40 h5 t
  have h11 : ¬ p false 1 4 := fun t => c838 h _x11 t _x16 _x17 _x14 _x15
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c1024 h _x1 _x2 h1 _x6 h11 t h4 _x20)
  have h14 : ¬ p true 2 5 := fun t => c451 h h6 h7 t _x31 h12 h5
  have h15 : ¬ p false 0 3 := fun t => c246 h _x4 t _x18 _x11 h0 h13
  have h16 : ¬ p false 5 6 := fun t => c754 h _x11 h0 h13 _x16 _x17 t
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : ¬ p true 3 6 := fun t => c533 h h17 h9 _x31 _x40 h5 t
  have h20 : ¬ p true 3 5 := fun t => c571 h h6 h17 t _x31 h12 h5
  have h21 : ¬ p true 2 4 := fun t => c417 h h7 h9 _x31 h18 h5 t
  have h22 : ¬ p true 3 4 := fun t => c537 h h17 h9 _x31 h18 h5 t
  exact c1437 h h8 h21 h14 h10 h3 h22 h20 h19
theorem c17065 (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h4 : ¬ p false 1 4 := fun t => c248 h _x4 _x3 _x18 h3 h0 t
  have h5 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 _x8 h2 h3 t
  exact c1024 h _x1 _x2 _x5 _x6 h4 h5 _x19 _x20
theorem c17066 (_x16 : p false 3 4) (_x40 : p true 4 5) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17059 h t _x40 _x10 _x6 _x18 _x4 _x8 _x1)
  have h3 : ¬ p false 4 6 := fun t => c17062 h t _x40 _x10 _x6 _x18 _x4 _x8 _x1
  have h4 : ¬ p false 0 2 := fun t => c17063 h t h3 h2 _x40 h1 _x6 _x18 _x4 _x8 _x1
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h6 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h10 : ¬ p false 0 5 := fun t => c720 h t _x4 _x16 _x18 h9 h2
  have h11 : ¬ p false 4 5 := fun t => c770 h h7 h0 h2 t _x16 _x18
  have h12 : ¬ p false 3 5 := fun t => c17064 h t _x16 h4 h3 h2 _x40 h1 h7 _x6 _x18 h9 _x4 _x1
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p false 0 3 := fun t => c17065 h t h11 h10 h4 h3 _x6 _x18 _x4 _x8 _x1
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c1078 h _x1 h4 h14 _x6 _x10 h12 h11 t)
  have h17 : ¬ p true 1 4 := fun t => c571 h h8 h15 h13 h1 t h5
  have h18 : ¬ p false 1 4 := fun t => c774 h t h0 h2 h16 _x18 _x16
  exact c9 h h18 h17
theorem c17067 (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p false 0 5 := fun t => c366 h t _x3 _x18 h2 h0 _x14
  exact c17065 h _x3 _x19 h3 _x2 _x20 _x6 _x18 _x4 _x8 _x1
theorem c17068 (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p false 0 3 := fun t => c17067 h t _x19 _x2 _x20 _x14 _x6 _x18 _x4 _x8 _x1
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c1028 h _x1 _x2 h2 _x6 t _x16 _x19 _x20)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c1027 h _x1 _x2 h2 _x6 t _x16 _x19 _x20)
  exact c830 h h1 h3 h4 _x14 _x17 _x18
theorem c17069 (_x40 : p true 4 5) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c17059 h t _x40 _x10 _x6 _x18 _x4 _x8 _x1)
  have h8 : ¬ p false 4 6 := fun t => c17062 h t _x40 _x10 _x6 _x18 _x4 _x8 _x1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 0 2 := fun t => c17063 h t h8 h7 _x40 h1 _x6 _x18 _x4 _x8 _x1
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c17066 h t _x40 _x10 _x6 _x18 _x4 _x8 _x1
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c527 h h4 h6 h1 t h13 h9
  have h15 : ¬ p true 2 3 := fun t => c69 h h11 h6 h1 _x40 h13 t
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c17068 h t h16 h12 h10 h8 h7 _x6 _x18 _x4 _x8 _x1)
  have h19 : ¬ p false 2 4 := fun t => c814 h h3 _x8 h16 h18 t h5
  have h20 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h7 h18
  have h21 : ¬ p false 1 4 := fun t => c844 h h3 t h18 h16 h17 h5
  exact c1030 h _x1 h10 h20 _x6 h21 h19 h12 h8
theorem c17070 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c16392 h _x18 t _x20 _x10 _x8 h1 _x14 _x4 _x1)
  exact c784 h _x8 h0 h1 _x20 _x19 h2
theorem c17071 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 5 := fun t => c17069 h t _x10 _x6 _x18 _x4 _x8 _x1
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p false 0 2 := fun t => c17057 h t _x14 _x10 _x6 _x18 _x4 _x8 _x1
  have h11 : ¬ p false 4 6 := fun t => c17070 h t _x14 h2 _x10 _x18 _x4 _x8 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c407 h h6 h8 h3 h9 t h12
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c246 h _x4 t _x18 h5 h0 h14
  have h16 : ¬ p false 3 5 := fun t => c814 h h5 _x8 t h2 h14 h7
  exact c16391 h h14 h10 _x18 h16 h15 _x10 _x8 _x14 _x4 _x1
theorem c17072 (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 4 5 := fun t => c17069 h t _x10 _x6 _x18 _x4 _x8 _x1
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c17071 h t _x10 _x6 _x18 _x4 _x8 _x1)
  have h10 : ¬ p false 3 4 := fun t => c806 h h2 _x8 t h8 h9 h4
  have h11 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h9 h8
  have h12 : ¬ p false 4 6 := fun t => c772 h _x8 h0 h9 h8 t _x18
  have h13 : ¬ p false 1 4 := fun t => c820 h t _x8 _x18 h4 h9 h8
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h16 : ¬ p true 3 5 := fun t => c527 h h3 h5 h6 t h14 h15
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c660 h _x4 t h4 _x18 h17 h8
  have h19 : ¬ p false 2 4 := fun t => c814 h h2 _x8 h17 h8 t h4
  exact c1030 h _x1 h18 h11 _x6 h13 h19 h10 h12
theorem c17073 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 _x15 h0 _x10
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c16430 h _x18 _x20 _x27 _x10 t _x15 _x14 _x4 _x1)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  exact c10284 h h3 h2
theorem c17074 (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c17072 h t _x6 _x18 _x4 _x8 _x1)
  have h1 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p false 4 6 := fun t => c17073 h t _x14 h0 h3 _x18 h4 _x4 _x1
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c16468 h _x18 t h6 h3 h0 _x8 h4 h5 _x4 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c600 h t _x4 h9 _x18 h2 h0
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c10284 h h11 t
  have h13 : ¬ p true 1 5 := fun t => c16442 h _x18 t h9 h7 h3 h0 h12 h4 _x14 _x4 _x1
  exact c16450 h _x18 h13 h8 h6 h3 h0 h12 h4 _x14 _x4 _x1
theorem c17075 (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17074 h t _x6 _x18 _x4 _x8 _x1)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c17072 h t _x6 _x18 _x4 _x8 _x1)
  have h3 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 h6 h0 h2
  have h9 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h6 _x20
  have h10 : ¬ p false 3 4 := fun t => c808 h h2 _x8 t _x20 h6 h1
  have h11 : ¬ p false 0 2 := fun t => c452 h _x4 t h1 h2 h4 _x20
  have h12 : ¬ p false 4 5 := fun t => c772 h _x8 h0 h1 t _x20 _x18
  have h13 : ¬ p false 2 4 := fun t => c822 h h2 _x8 _x18 _x20 t h1
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h15 : ¬ p false 3 5 := fun t => c17061 h t h10 h12 h11 h9 _x20 h1 h4 _x6 h6 _x8 _x1
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c1031 h _x1 h11 h9 _x6 t h13 h10 h12)
  have h18 : ¬ p true 1 3 := fun t => c10284 h h14 t
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  exact c16832 h _x20 _x18 h17 h16 h6 h18 h19 h5 h2 h1 _x4 h7
theorem c17076 (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 4 6 := fun t => c17075 h t _x6 _x18 _x4 _x8 _x1
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17074 h t _x6 _x18 _x4 _x8 _x1)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c17072 h t _x6 _x18 _x4 _x8 _x1)
  have h3 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h6 : ¬ p false 3 4 := fun t => c98 h _x4 _x2 h1 h2 _x8 t
  have h7 : ¬ p false 1 4 := fun t => c222 h _x4 _x2 h5 _x18 _x8 t
  have h8 : ¬ p false 0 5 := fun t => c342 h t _x2 h5 _x18 _x8 h2
  have h9 : ¬ p false 0 3 := fun t => c332 h t _x2 h1 h2 h4 _x18
  have h10 : ¬ p false 4 5 := fun t => c460 h _x4 _x2 h5 h4 h2 t
  exact c1018 h _x1 h9 h8 _x6 h7 h6 h10 h0
theorem c17077 (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 2 := fun t => c17076 h t _x6 _x18 _x4 _x8 _x1
  have h1 : ¬ p false 4 6 := fun t => c17075 h t _x6 _x18 _x4 _x8 _x1
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17074 h t _x6 _x18 _x4 _x8 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c17072 h t _x6 _x18 _x4 _x8 _x1)
  have h4 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h7 : ¬ p false 0 5 := fun t => c720 h t _x4 _x16 _x18 h6 h2
  exact c12241 h _x16 h0 h5 _x18 h7 _x3 h2 h6 h3 _x1 h1 _x8
theorem c17078 (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 2 := fun t => c17076 h t _x6 _x18 _x4 _x8 _x1
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 4 6 := fun t => c17075 h t _x6 _x18 _x4 _x8 _x1
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c17074 h t _x6 _x18 _x4 _x8 _x1)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c17072 h t _x6 _x18 _x4 _x8 _x1)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 0 3 := fun t => c17067 h t _x19 h0 h2 h4 _x6 _x18 _x4 _x8 _x1
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c17077 h t h10 _x6 _x18 _x4 _x8 _x1
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 3 5 := fun t => c17068 h _x19 t h12 h0 h2 h4 _x6 _x18 _x4 _x8 _x1
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c1028 h _x1 h0 h10 _x6 t h12 _x19 h2)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c1027 h _x1 h0 h10 _x6 t h12 _x19 h2)
  have h17 : ¬ p true 2 5 := fun t => c16468 h _x18 h13 h2 h6 h5 _x8 h7 t _x4 _x1
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h19 : ¬ p true 1 3 := fun t => c6727 h h14 _x6 t
  have h20 : ¬ p false 0 5 := fun t => c16842 h t h2 h10 _x6 h15 h12 h7 _x8 h14 h4 _x4
  have h21 : ¬ p false 5 6 := fun t => c824 h h15 _x8 _x18 t h4 h16
  have h22 : ¬ p true 2 6 := fun t => c16831 h t h1 h9 _x18 h11 _x8 h18 h6 h5 h4
  have h23 : ¬ p true 1 5 := fun t => c527 h h6 h8 t h18 h13 h3
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h26 : ¬ p true 1 4 := fun t => c515 h h6 h8 t h13 h18 h25
  have h27 : ¬ p true 2 4 := fun t => c645 h h11 h1 t h3 h25 h18
  exact c16841 h h24 h27 h26 h25 h17 h1 h23 h3 h22 h13 h19 h18 h8
theorem c17079 (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h2 : ¬ p true 1 6 := fun t => c17056 h t _x6 _x18 _x4 _x8 _x1
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c17072 h t _x6 _x18 _x4 _x8 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c17074 h t _x6 _x18 _x4 _x8 _x1)
  have h6 : ¬ p false 4 6 := fun t => c17075 h t _x6 _x18 _x4 _x8 _x1
  have h7 : ¬ p false 0 2 := fun t => c17076 h t _x6 _x18 _x4 _x8 _x1
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c17078 h t _x6 _x18 _x4 _x8 _x1)
  have h9 : ¬ p false 3 4 := fun t => c778 h h4 h0 h1 _x18 t h8
  have h10 : ¬ p false 0 3 := fun t => c580 h _x4 t _x18 h3 h4 h8
  have h11 : ¬ p false 1 4 := fun t => c820 h t _x8 _x18 h1 h5 h8
  exact c16849 h _x6 h10 h7 h6 _x18 h11 h9 h1 _x8 h4 _x1
end A5.SevenCert
