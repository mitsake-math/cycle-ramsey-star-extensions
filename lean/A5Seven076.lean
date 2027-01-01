import A5Seven075
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c16477 (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c16476 h t _x41 _x30 _x31 _x34 _x23 _x28 _x24 _x40 _x37 _x27 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1388 h _x28 _x29 _x30 _x31 _x27 t _x41 h0)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1389 h _x28 _x29 _x30 _x31 _x27 t _x41 h0)
  exact c699 h _x26 _x24 h1 h2 _x34 _x40
theorem c16478 (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x16 : ¬ p false 3 4) (_x27 : ¬ p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 1 2 := fun t => c33 h h4 h2 t _x35 h3 h1
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 h8 _x18 _x20
  have h10 : ¬ p false 2 4 := fun t => c254 h h7 _x4 t h0 h8 _x18
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c1036 h _x1 h9 _x3 _x5 t h10 _x16 _x19)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h14 : ¬ p false 3 5 := fun t => c590 h h7 _x4 h12 _x10 t _x18
  have h15 : ¬ p false 2 3 := fun t => c250 h h7 _x4 h12 h0 t _x18
  have h16 : ¬ p true 1 5 := fun t => c61 h h4 h2 t _x35 h13 h1
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h19 : ¬ p true 1 4 := fun t => c53 h h11 h2 t h1 h17 _x35
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c16477 h t h19 h16 h13 h11 h5 h6 h4 h3 h1 _x27 _x29)
  have h21 : ¬ p true 2 6 := fun t => c689 h h6 h4 h1 h20 t _x35
  have h22 : ¬ p true 5 6 := fun t => c673 h h6 h4 h18 h13 h20 t
  have h23 : ¬ p true 3 6 := fun t => c643 h h6 h11 h13 h20 t h17
  exact c1390 h h5 _x29 h19 h16 _x27 h21 h23 h22
theorem c16479 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 2 3 := fun t => c846 h _x10 _x9 _x20 _x15 t _x17
  exact c16323 h _x17 _x9 h0 _x20 _x6 _x11 _x10 _x8 _x14 _x4
theorem c16480 (_x2 : p false 0 2) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c436 h _x4 _x2 h0 _x10 t _x20
  have h2 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t _x8 _x11 _x20
  exact c16318 h _x2 _x5 _x3 h1 _x18 h2 _x20 _x6 _x10 _x8 _x14
theorem c16481 (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 _x15 h0 _x10
  have h2 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 _x15 _x20
  have h3 : ¬ p false 4 5 := fun t => c482 h _x6 _x4 t _x10 h0 _x15
  have h4 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 h0 _x15
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 2 4 := fun t => c16410 h _x17 t _x20 _x6 _x8 _x15 _x14 _x4 h5
  have h7 : ¬ p false 1 4 := fun t => c16479 h t _x17 _x11 _x20 _x6 _x10 _x8 _x15 _x14 _x4
  exact c1036 h _x1 _x2 h2 h1 h7 h6 h4 h3
theorem c16482 (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 4 5 := fun t => c482 h h1 _x4 t _x10 h0 _x15
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 3 4 := fun t => c258 h h1 _x4 t h4 h0 _x15
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 0 3 := fun t => c228 h _x4 t h4 h0 _x15 _x20
  have h10 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 _x15 h0 _x10
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h13 : ¬ p true 1 2 := fun t => c33 h h11 h8 t h7 h3 h6
  have h14 : ¬ p false 3 6 := fun t => c16478 h t h10 h9 _x20 h2 h5 _x27 _x10 _x29 h7 _x4 _x1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c539 h h12 h8 t h15 h6 h3
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c16480 h t h17 h14 h10 h9 _x20 h1 _x10 h4 _x14 _x4
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c653 h h11 h19 h7 h3 t h15
  have h21 : ¬ p false 3 5 := fun t => c16481 h t h18 h17 _x20 h1 _x10 h4 _x15 _x14 _x4 _x1
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h23 : ¬ p true 1 4 := fun t => c53 h h19 h8 t h6 h22 h7
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  have h25 : ¬ p false 2 3 := fun t => c252 h h1 _x4 h24 h4 t _x15
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h27 : p false 5 6 := Classical.byContradiction (fun t => c1668 h h9 h25 h5 h14 h10 _x14 h2 t)
  have h28 : ¬ p true 1 5 := fun t => c69 h h19 h8 t h3 h6 h26
  have h29 : ¬ p false 2 4 := fun t => c474 h h1 _x4 t h0 _x10 h27
  have h30 : ¬ p true 2 4 := fun t => c16477 h h20 h23 h28 t h19 h13 h12 h11 h3 h6 _x27 _x29
  exact c13 h h29 h30
theorem c16483 (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t h0 _x8 _x18
  have h2 : ¬ p false 0 2 := fun t => c314 h _x6 t h0 _x10 _x17 _x18
  exact c1032 h _x1 h2 _x3 _x5 h1 _x16 _x19 _x20
theorem c16484 (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p false 4 5 := fun t => c482 h _x6 _x4 t _x10 h0 _x15
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 h0 _x15
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 3 := fun t => c362 h _x6 t _x17 _x10 h0 _x15
  have h9 : ¬ p false 0 5 := fun t => c378 h _x6 t _x17 _x8 h0 _x15
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h12 : ¬ p false 3 6 := fun t => c16483 h t h9 h8 _x17 _x20 h2 h4 _x6 _x10 _x8 _x4 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c539 h h11 h7 t h13 h5 h3
  have h15 : ¬ p true 0 2 := fun t => c653 h h10 t h6 h3 h1 h13
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : ¬ p false 5 6 := fun t => c310 h _x6 h17 h0 _x8 _x17 t
  have h19 : ¬ p false 2 3 := fun t => c326 h _x6 h17 t _x17 _x10 h16
  exact c1668 h h8 h19 h4 h12 h9 _x14 h2 h18
theorem c16485 (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 5 := fun t => c368 h t _x3 _x18 _x15 h0 _x10
  have h4 : ¬ p false 1 4 := fun t => c248 h _x4 _x3 _x18 _x15 h0 t
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c1763 h h4 _x13 _x16 _x20 h3 _x14 _x17 t)
  have h8 : ¬ p true 2 3 := fun t => c51 h h5 _x22 h6 h1 t h2
  have h9 : ¬ p false 2 3 := fun t => c354 h _x6 _x3 t h0 _x10 h7
  exact c12 h h9 h8
theorem c16486 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x27 : ¬ p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 4 5 := fun t => c482 h h4 h3 t _x10 h0 _x15
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 3 4 := fun t => c258 h h4 h3 t h7 h0 _x15
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 2 4 := fun t => c254 h h4 h3 t h0 h7 _x18
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p false 0 3 := fun t => c16485 h t h11 _x18 _x17 _x20 h8 h4 _x10 _x15 _x14 h3 _x22
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c33 h h14 _x22 t h10 h6 h9
  have h16 : ¬ p true 1 6 := fun t => c545 h h14 _x22 t h2 h6 h1
  have h17 : ¬ p true 1 5 := fun t => c61 h h14 _x22 t h10 h12 h9
  have h18 : ¬ p true 1 4 := fun t => c49 h h14 _x22 t h12 h10 h1
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : ¬ p true 2 6 := fun t => c16333 h h6 h12 h14 h2 _x27 h19 _x10 h15 _x29 t h10 _x25 _x22
  have h22 : ¬ p false 0 2 := fun t => c222 h h3 t _x15 _x18 h7 h20
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h24 : ¬ p true 3 6 := fun t => c653 h h14 h23 h10 h6 h2 t
  have h25 : ¬ p true 5 6 := fun t => c657 h h14 h23 h10 t h2 h9
  exact c1390 h h15 _x29 h18 h17 _x27 h21 h24 h25
theorem c16487 (_x3 : p false 0 3) (_x34 : p true 2 4) (_x21 : p false 5 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c348 h t _x3 _x8 h0 _x15 _x21
  have h2 : ¬ p false 0 2 := fun t => c344 h _x3 t _x15 _x21 _x10 _x8
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  exact c643 h h3 h4 _x34 _x41 _x39 _x38
theorem c16488 (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16424 h t _x29 _x14 _x25 _x1)
  have h7 : ¬ p true 0 6 := fun t => c16475 h t _x29 _x14 _x25 _x1
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c258 h h8 h3 t h5 h0 h1
  have h10 : ¬ p false 4 5 := fun t => c482 h h8 h3 t h6 h0 h1
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : ¬ p false 4 6 := fun t => c16482 h t h7 h6 _x29 h1 _x14 h3 _x1
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p false 3 5 := fun t => c16484 h t h13 h8 h6 h5 h1 _x14 h3 _x1
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p false 3 6 := fun t => c16486 h t h15 h13 h7 h6 _x29 h1 _x14 _x25 h4
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c2332 h h11 h16 t h14 h12 h18
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 2 4 := fun t => c474 h h8 h3 t h0 h6 h20
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : ¬ p false 0 3 := fun t => c16487 h t h22 h20 h18 h16 h14 h6 h5 h1
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h25 : ¬ p true 1 6 := fun t => c545 h h24 h4 t h14 h12 h16
  have h26 : ¬ p true 1 4 := fun t => c49 h h24 h4 t h22 h2 h16
  have h27 : ¬ p true 0 2 := fun t => c653 h h24 t h2 h12 h14 h18
  have h28 : ¬ p true 0 5 := fun t => c703 h t h24 h18 h14 h22 h2
  exact c3014 h h25 h26 _x29 h28 h27 h7 _x25 h16 h22 h18 h14
theorem c16489 (_x8 : p false 1 3) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 6 := fun t => c606 h _x5 _x4 _x20 t _x8 _x17
  have h2 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 _x8 _x18 _x20
  exact c1171 h _x1 _x9 _x10 h1 h2 _x12 _x13 _x14
theorem c16490 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c16488 h t _x14 _x25 _x1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 2 3 := fun t => c726 h h4 h7 _x20 h5 t _x17
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c275 h _x27 h8 h2 h10 h6 t
  have h12 : ¬ p true 3 6 := fun t => c287 h _x27 h8 h1 h6 h10 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : ¬ p false 1 4 := fun t => c468 h h4 h7 t h0 h5 h13
  have h16 : ¬ p false 2 4 := fun t => c712 h h4 h7 t h5 h14 _x17
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : ¬ p true 4 6 := fun t => c407 h _x27 h8 h1 h6 h18 t
  have h20 : ¬ p false 1 3 := fun t => c16489 h t h16 h15 h14 h9 _x17 _x20 _x10 h4 _x14 h7 _x1
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c1186 h _x1 h20 h15 _x10 t h9 h16 _x14)
  have h22 : ¬ p false 4 5 := fun t => c660 h h7 h21 h5 h14 _x17 t
  have h23 : ¬ p false 3 4 := fun t => c662 h h4 h21 h5 _x20 t _x17
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h26 : ¬ p true 2 6 := fun t => c399 h _x27 h8 h17 h24 h6 t
  exact c15931 h h21 _x17 h17 h12 h26 h25 _x25 h19 h10 h8 _x27 h2
theorem c16491 (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 3 6 := fun t => c16392 h t _x17 _x20 _x10 _x8 _x15 _x14 _x4 _x1
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c287 h _x27 h3 h1 h2 t h5
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c13060 h h5 t _x29 _x1 _x17)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  exact c252 h h0 _x4 h7 _x8 h8 _x15
theorem c16492 (_x3 : p false 0 3) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c248 h _x4 _x3 _x18 _x15 h0 t
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13058 h h4 t _x29 _x17)
  have h6 : ¬ p false 1 6 := fun t => c246 h _x4 _x3 _x18 t h0 h5
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c13306 h h6 _x8 t _x16 h1 _x14 _x1 _x15 h5 h4)
  exact c698 h h3 _x3 _x18 _x15 h5 h7
theorem c16494 (_x2 : p false 0 2) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c194 h _x6 _x2 h0 t _x16 _x18
  have h2 : ¬ p false 5 6 := fun t => c636 h _x5 _x2 _x13 _x16 _x18 t
  have h3 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 h0 t _x18 _x16
  have h4 : ¬ p false 4 5 := fun t => c658 h _x5 _x2 _x15 _x18 _x16 t
  exact c1317 h _x1 _x8 h1 h3 _x14 _x17 h4 h2
theorem c16495 (_x13 : p false 2 4) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 0 2 := fun t => c16494 h t _x13 _x16 _x18 _x8 h1 _x17 h4 _x15 _x14 _x4 _x1
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c335 h _x27 h8 h5 h2 _x29 t
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 h8
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : ¬ p false 5 6 := fun t => c476 h h4 _x4 _x13 h0 h11 t
  have h14 : ¬ p true 5 6 := fun t => c275 h _x27 h6 _x29 h12 h5 t
  exact c21 h h13 h14
theorem c16496 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c16492 h t _x16 _x18 _x8 _x17 _x29 _x15 _x14 _x4 _x1
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p false 2 4 := fun t => c16495 h t _x16 _x18 _x8 _x17 _x27 _x29 _x15 _x14 _x4 _x1
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c13058 h t h6 _x29 _x17)
  have h9 : ¬ p false 0 2 := fun t => c194 h h1 t h0 h8 _x16 _x18
  have h10 : ¬ p false 4 5 := fun t => c498 h h1 h3 t h8 h0 _x15
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  exact c97 h h5 h11 h7 h12 _x31 _x29
theorem c16497 (_x3 : p false 0 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 4 6 := fun t => c527 h _x27 h2 _x31 h1 _x37 t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c16488 h t _x14 _x25 _x1)
  have h6 : ¬ p true 2 6 := fun t => c279 h _x27 h2 h5 h1 h4 t
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 1 4 := fun t => c248 h h10 _x3 _x18 h9 h0 t
  have h12 : ¬ p false 1 6 := fun t => c246 h h10 _x3 _x18 t h0 _x13
  have h13 : ¬ p false 4 5 := fun t => c698 h h8 _x3 _x18 h9 _x13 t
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h15 : ¬ p true 3 6 := fun t => c13060 h t h11 h5 _x1 _x17
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h18 : ¬ p true 5 6 := fun t => c515 h _x27 h2 h14 _x37 h1 t
  have h19 : ¬ p true 0 2 := fun t => c53 h t h2 h14 _x37 h1 h4
  have h20 : ¬ p true 0 3 := fun t => c567 h _x27 t _x37 h17 _x31 h16
  exact c1137 h h19 h20 _x25 h7 h6 h15 h3 h18
theorem c16498 (_x9 : p false 1 4) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c10485 h _x15 _x22 _x9 _x16 h0 t _x14 _x13 _x6 _x29)
  exact c250 h _x6 _x4 _x9 h0 h1 _x18
theorem c16499 (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c16488 h t _x14 _x25 _x1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 0 3 := fun t => c16497 h t _x13 h1 _x18 _x17 _x27 _x31 _x14 _x25 _x1
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c61 h h12 h10 _x31 h8 t h1
  have h14 : ¬ p false 1 4 := fun t => c16498 h t _x13 _x16 _x18 h3 h2 h7 _x14 h9 h10
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c10509 h _x1 h14 _x16 h0 t _x14 h13 h3 h2)
  have h17 : ¬ p true 5 6 := fun t => c515 h _x27 h10 h15 h1 h4 t
  have h18 : ¬ p false 5 6 := fun t => c708 h h6 h9 _x13 h16 _x18 t
  exact c21 h h18 h17
theorem c16500 (_x18 : p false 3 6) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16488 h t _x14 _x25 _x1)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 4 := fun t => c16496 h t _x18 _x8 _x17 _x27 _x31 h1 h2 _x14 h4 _x1
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p false 2 4 := fun t => c16499 h t h6 _x18 _x17 _x27 _x31 _x14 _x25 _x1
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c13058 h t h8 h1 _x17)
  have h11 : ¬ p true 0 3 := fun t => c61 h t h5 _x31 h3 h9 h7
  have h12 : ¬ p false 0 3 := fun t => c248 h h4 t _x18 h2 h0 h10
  exact c3 h h12 h11
theorem c16501 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c16488 h t _x14 _x25 _x1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 3 5 := fun t => c16490 h t _x20 _x27 _x10 _x14 _x25 _x1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h9 t h2)
  have h12 : ¬ p true 2 6 := fun t => c279 h _x27 h8 h2 h10 h6 t
  have h13 : ¬ p false 1 3 := fun t => c16491 h t h9 _x20 _x27 _x10 h2 h5 _x14 h7 _x1
  have h14 : ¬ p false 3 6 := fun t => c16500 h t h13 h9 _x27 h1 _x14 _x25 _x1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c331 h _x27 t h6 h1 h2 h15
  have h17 : ¬ p true 1 2 := fun t => c267 h _x27 h8 t h6 h10 h15
  have h18 : ¬ p true 2 3 := fun t => c287 h _x27 h8 h1 h6 t h15
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c13060 h h15 t h2 _x1 h9)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : ¬ p false 4 5 := fun t => c498 h h11 h4 t h19 h0 h5
  have h22 : ¬ p true 4 6 := fun t => c15594 h t h5 h11 _x27 h10 h20 h8 h1 h2
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h24 : ¬ p true 3 4 := fun t => c531 h _x27 h8 h1 h23 t h15
  have h25 : ¬ p true 1 4 := fun t => c519 h _x27 h8 t h23 h10 h15
  exact c1505 h h16 h17 h18 h12 _x25 h25 h24 h22
theorem c16502 (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c712 h _x5 _x4 _x13 _x15 t _x17
  have h2 : ¬ p false 1 3 := fun t => c134 h _x5 _x4 _x13 h0 t _x17
  have h3 : ¬ p false 0 6 := fun t => c736 h t _x5 _x17 _x16 _x13 _x15
  have h4 : ¬ p false 5 6 := fun t => c666 h _x4 _x2 _x15 t _x17 _x16
  exact c1368 h _x1 h2 _x9 _x10 h3 h1 _x20 h4
theorem c16503 (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 2 4 := fun t => c407 h _x27 h1 h2 _x35 t h3
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c134 h h7 _x4 h5 h0 t _x17
  have h9 : ¬ p false 3 6 := fun t => c712 h h7 _x4 h5 _x15 t _x17
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c331 h _x27 t _x35 h2 _x29 h10
  have h12 : ¬ p true 2 3 := fun t => c287 h _x27 h1 h2 _x35 t h10
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p false 1 4 := fun t => c130 h h7 _x4 t h0 h14 _x17
  have h16 : ¬ p false 3 4 := fun t => c16502 h t h15 h13 _x17 h5 _x20 _x10 h7 _x15 _x4 _x1
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c809 h h2 _x29 h17 h3 t _x35
  have h19 : ¬ p true 3 5 := fun t => c527 h _x27 h1 h2 t h17 h3
  have h20 : ¬ p true 4 5 := fun t => c531 h _x27 h1 h2 t h17 h10
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c1543 h h11 h12 h4 h18 h6 h19 h20 t)
  have h23 : ¬ p false 0 6 := fun t => c724 h t _x4 h21 _x17 h14 _x15
  have h24 : ¬ p true 0 3 := fun t => c537 h t h1 h2 h22 h3 h17
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c1368 h _x1 h8 h15 _x10 h23 h9 _x20 t)
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h24)
  exact c696 h _x4 h26 _x17 h25 _x15 h5
theorem c16504 (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c16488 h t _x14 _x25 _x1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 4 6 := fun t => c16501 h t _x27 _x10 _x14 _x25 _x1
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c407 h _x27 h6 h1 h4 t h8
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c16503 h t h7 _x27 _x10 h2 h3 h4 h5 _x1
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h11 t h2)
  have h14 : ¬ p true 3 4 := fun t => c527 h _x27 h6 h1 h12 t h8
  have h15 : ¬ p false 2 3 := fun t => c15594 h h8 h3 h13 _x27 h12 t h6 h1 h2
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : ¬ p false 1 3 := fun t => c258 h h13 h5 h16 t h0 h3
  have h19 : ¬ p false 3 6 := fun t => c16495 h h10 h16 t h18 h11 _x27 h2 h3 _x14 h5 _x1
  have h20 : ¬ p true 3 6 := fun t => c287 h _x27 h6 h1 h4 h17 t
  exact c18 h h19 h20
theorem c16505 (_x18 : p false 3 6) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c16488 h t _x14 _x25 _x1)
  have h3 : ¬ p true 0 6 := fun t => c16504 h t _x10 _x14 _x25 _x1
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h3 h2)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h3 h2)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h3 h2)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p false 2 3 := fun t => c726 h h10 h11 _x20 h7 t h8
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c67 h t h1 h5 h6 h4 h13
  have h15 : ¬ p false 2 4 := fun t => c11192 h t h3 h2
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c11934 h t _x10 h10 h12 _x20 _x18 h11 _x1 _x14 h8 h15 h16)
  have h19 : ¬ p true 3 6 := fun t => c11880 h _x18 h17 t h18 _x20 h0 h3 h2
  have h20 : ¬ p false 1 6 := fun t => c318 h h10 h18 h0 t _x18 h8
  have h21 : ¬ p false 3 4 := fun t => c662 h h10 h18 h7 _x20 t h8
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h24 : ¬ p true 0 2 := fun t => c41 h t h1 h2 h23 h6 h17
  exact c11935 h h22 h24 h23 h5 h19 _x25 h14 h13 h17 h3 h2
theorem c16506 (_x16 : p false 3 4) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x6 : p false 0 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 3 := fun t => c378 h _x6 _x5 _x17 t h0 _x15
  have h2 : ¬ p false 1 4 := fun t => c616 h _x6 _x5 _x17 _x16 t _x11
  have h3 : ¬ p false 0 2 := fun t => c662 h _x5 t _x15 _x20 _x16 _x17
  exact c1186 h _x1 h1 h2 _x10 h3 _x12 _x13 _x14
theorem c16507 (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c16488 h t _x14 _x25 _x1)
  have h3 : ¬ p true 0 6 := fun t => c16504 h t _x10 _x14 _x25 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h3 h2)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h8 : ¬ p false 1 3 := fun t => c378 h h7 h6 h4 t h0 h1
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h3 h2)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h3 h2)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h3 h2)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t h3 h2
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h17 : ¬ p false 2 3 := fun t => c726 h h6 h15 _x20 h1 t h4
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p false 3 6 := fun t => c16505 h t _x20 _x10 _x14 _x25 _x1
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c859 h t h13 h11 h9 h18 h20
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 3 4 := fun t => c16506 h t h22 h17 _x20 h12 h4 h7 _x10 h6 h1 _x14 _x1
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h25 : ¬ p true 0 2 := fun t => c41 h t h16 h2 h24 h11 h14
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h25)
  have h27 : ¬ p false 4 5 := fun t => c664 h h10 h26 h1 _x20 t h4
  have h28 : ¬ p false 5 6 := fun t => c320 h h10 h26 h0 h22 t h4
  exact c1662 h h8 h17 h23 h19 _x10 _x14 h27 h28
theorem c16508 (_x12 : p false 2 3) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x31 : p true 1 5) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 3 6 := fun t => c823 h _x31 _x29 t _x41 h2 _x35
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 0 2 := fun t => c11943 h t _x31 _x12 _x41 _x15 _x4 _x22 _x35 _x27 _x29
  have h9 : ¬ p false 1 6 := fun t => c380 h h5 h7 h4 _x12 h0 t
  have h10 : ¬ p false 5 6 := fun t => c716 h h7 _x4 h1 _x12 _x15 t
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  exact c11946 h h11 _x37 h12 h8 h3 _x41 _x22 _x35 _x27 _x29
theorem c16509 (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x8 : ¬ p false 1 3) (_x40 : p true 4 5) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c1186 h _x1 _x8 _x9 _x10 t _x12 _x13 _x14)
  have h6 : ¬ p true 1 6 := fun t => c795 h t _x29 h4 h3 _x40 _x41
  have h7 : ¬ p false 1 6 := fun t => c318 h h2 h5 h0 t _x18 _x17
  exact c11 h h7 h6
theorem c16510 (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16488 h t _x14 _x25 _x1)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : ¬ p true 0 6 := fun t => c16504 h t _x10 _x14 _x25 _x1
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h9 h1)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t h9 h1
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h9 h1)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h9 h1)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h9 h1)
  have h16 : ¬ p false 1 3 := fun t => c378 h h10 h3 h11 t h0 h4
  have h17 : ¬ p false 4 6 := fun t => c16507 h t _x10 _x14 _x25 _x1
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c823 h h8 h1 t h18 h15 h5
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 1 4 := fun t => c248 h h6 h14 h20 h4 h0 t
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c16509 h t h21 h20 h18 h16 h13 h12 h11 _x10 h1 _x14 _x1)
  have h23 : ¬ p true 0 2 := fun t => c11943 h t h8 h22 h18 h4 h6 h7 h5 h9 h1
  have h24 : ¬ p false 4 5 := fun t => c724 h h10 h6 t h11 h22 h4
  have h25 : ¬ p false 1 6 := fun t => c380 h h10 h3 h11 h22 h0 t
  have h26 : p true 3 4 := Classical.byContradiction (fun t => c16508 h h22 t h18 h9 h8 h1 h4 h5 h6 h7)
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h23)
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h25 t)
  have h29 : p false 3 4 := Classical.byContradiction (fun t => c1267 h _x1 h16 _x10 h25 h12 t h24 h17)
  have h30 : ¬ p false 5 6 := fun t => c666 h h6 h27 h4 t h11 h29
  have h31 : ¬ p true 5 6 := fun t => c803 h h28 h1 h26 h15 h5 t
  exact c21 h h30 h31
theorem c16511 (_x16 : p false 3 4) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c488 h h2 _x4 t _x15 h0 _x10
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 0 2 := fun t => c78 h _x4 t h0 _x10 _x17 _x16
  have h6 : ¬ p false 2 3 := fun t => c140 h h2 _x4 _x16 t h0 _x10
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : ¬ p true 1 4 := fun t => c203 h _x27 h7 h8 _x29 t h4
  have h10 : ¬ p true 5 6 := fun t => c275 h _x27 _x22 _x29 h8 _x35 t
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  exact c786 h h11 h0 _x15 h12 _x17 _x16
theorem c16512 (_x18 : p false 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 3 4 := fun t => c16511 h t _x27 _x17 _x10 _x29 _x15 _x35 _x4 h1
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c488 h h5 _x4 t _x15 h0 _x10
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c16462 h t _x17 _x18 h6 _x10 _x15 _x35 _x4 _x1
  have h9 : ¬ p false 2 4 := fun t => c712 h h5 _x4 t _x15 _x18 _x17
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : ¬ p true 3 5 := fun t => c691 h _x27 h10 t _x35 h11 h7
  have h13 : ¬ p true 1 2 := fun t => c227 h _x27 h10 _x29 t h11 h7
  have h14 : ¬ p true 5 6 := fun t => c683 h _x27 h10 h3 h11 _x35 t
  have h15 : ¬ p true 1 5 := fun t => c407 h _x27 h1 t _x35 h11 h7
  have h16 : ¬ p true 2 3 := fun t => c155 h _x27 h1 _x29 t h11 h7
  have h17 : ¬ p true 2 6 := fun t => c159 h _x27 h1 _x29 h3 h11 t
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c1555 h t h13 h16 h17 h4 h15 h12 h14)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h21 : ¬ p true 4 5 := fun t => c41 h h18 h1 _x29 h3 t _x35
  have h22 : ¬ p true 1 6 := fun t => c215 h _x27 h18 h11 h3 _x29 t
  have h23 : ¬ p false 1 4 := fun t => c468 h h5 _x4 t h0 _x15 h19
  have h24 : ¬ p false 0 6 := fun t => c370 h t h5 _x10 h0 h20 _x18
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c1030 h _x1 t h8 h24 h23 h9 h2 h6)
  exact c460 h _x4 h27 _x15 h26 _x10 h25
theorem c16513 (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 2 4 := fun t => c134 h h2 _x4 t h0 _x8 _x17
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c407 h _x27 _x22 t _x35 h4 _x41
  have h6 : ¬ p true 2 3 := fun t => c155 h _x27 _x22 _x29 t h4 _x41
  have h7 : ¬ p true 2 6 := fun t => c159 h _x27 _x22 _x29 _x37 h4 t
  have h8 : ¬ p true 1 2 := fun t => c147 h _x27 _x22 t h4 _x37 _x39
  have h9 : ¬ p true 0 2 := fun t => c165 h t _x22 _x29 _x39 _x41 h4
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h12 : ¬ p false 1 4 := fun t => c130 h h2 _x4 t h0 h10 _x17
  have h13 : ¬ p false 4 5 := fun t => c84 h _x4 h11 h10 _x8 _x10 t
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : ¬ p true 5 6 := fun t => c825 h h14 _x29 _x39 t _x35 h4
  have h17 : ¬ p true 3 5 := fun t => c519 h _x27 _x22 h14 h15 t _x39
  exact c1555 h h9 h8 h6 h7 h1 h5 h17 h16
theorem c16514 (_x31 : p true 1 5) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x35 : p true 2 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 2 4 := fun t => c407 h _x27 _x22 _x31 _x35 t _x41
  have h2 : ¬ p true 0 2 := fun t => c331 h _x27 t _x35 _x31 _x29 _x39
  have h3 : ¬ p true 2 3 := fun t => c287 h _x27 _x22 _x31 _x35 t _x39
  have h4 : ¬ p true 2 6 := fun t => c809 h _x31 _x29 _x37 _x41 t _x35
  have h5 : ¬ p true 3 5 := fun t => c527 h _x27 _x22 _x31 t _x37 _x41
  have h6 : ¬ p true 4 5 := fun t => c555 h _x27 _x24 _x29 _x31 t _x41
  have h7 : ¬ p true 5 6 := fun t => c537 h _x24 _x22 _x31 t _x41 _x37
  exact c1543 h h2 h3 h1 h4 h0 h5 h6 h7
theorem c16515 (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x31 : ¬ p true 1 5) (_x24 : p true 0 3) (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x35 : p true 2 5) (_x22 : p true 0 1) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c13066 h _x6 _x29 _x23 _x30 _x16 _x31 t)
  have h3 : ¬ p true 3 5 := fun t => c507 h _x27 _x22 _x29 t h2 _x41
  have h4 : ¬ p true 1 2 := fun t => c387 h _x27 _x22 t _x35 h2 _x41
  have h5 : ¬ p true 2 3 := fun t => c55 h _x24 _x22 _x30 h2 _x35 t
  have h6 : ¬ p true 5 6 := fun t => c503 h _x27 _x22 _x29 h0 h2 t
  exact c1555 h _x23 h4 h5 _x36 h1 _x31 h3 h6
theorem c16516 (_x12 : p false 2 3) (_x31 : ¬ p true 1 5) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 2 6 := fun t => c16368 h _x12 _x41 _x27 _x10 _x29 t _x35 _x4 _x22
  have h5 : ¬ p false 1 4 := fun t => c130 h h3 _x4 t h0 _x12 _x17
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c16515 h t h6 h4 _x31 _x24 _x6 _x16 _x27 _x41 _x29 _x35 _x22)
  have h8 : ¬ p true 4 5 := fun t => c41 h h7 _x22 _x29 h1 t _x35
  have h9 : ¬ p true 3 5 := fun t => c53 h h7 _x22 h6 h1 t _x35
  have h10 : ¬ p true 1 2 := fun t => c191 h _x27 h7 t _x29 h1 _x41
  have h11 : ¬ p true 2 3 := fun t => c203 h _x27 h7 t _x29 h6 _x41
  have h12 : ¬ p true 5 6 := fun t => c657 h _x24 h7 _x35 t _x41 h1
  have h13 : ¬ p true 2 4 := fun t => c215 h _x27 h7 t h1 _x29 _x32
  exact c1537 h h10 h11 h13 h4 _x31 h9 h8 h12
theorem c16517 (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x39 : p true 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c488 h h2 _x4 t _x15 h0 _x10
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c16511 h t _x27 _x17 _x10 _x29 _x15 _x35 _x4 _x22
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p false 1 3 := fun t => c16513 h t _x39 h6 _x27 _x17 h4 _x10 _x29 _x35 _x4 _x22
  have h8 : ¬ p false 1 6 := fun t => c480 h h2 _x4 _x13 _x15 t _x10
  have h9 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 _x10 h0 _x13
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : ¬ p true 1 5 := fun t => c16514 h t h11 _x39 h6 _x27 h4 _x29 _x35 _x22
  have h13 : ¬ p false 2 3 := fun t => c16516 h t h12 h11 h10 _x6 h5 _x27 _x17 h4 _x10 _x29 _x35 _x4 _x22
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c1734 h h9 h7 h13 h5 _x6 h8 h3 t)
  have h16 : ¬ p true 4 5 := fun t => c675 h _x27 h11 h14 _x35 t h4
  have h17 : ¬ p true 0 2 := fun t => c189 h t _x22 h10 h4 h6 h14
  have h18 : ¬ p false 1 4 := fun t => c468 h h2 _x4 t h0 _x15 h15
  have h19 : ¬ p true 1 4 := fun t => c13066 h _x6 _x29 h17 t h5 h12 h16
  exact c9 h h18 h19
theorem c16518 (_x6 : ¬ p false 0 6) (_x39 : p true 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c16511 h t _x27 _x17 _x10 _x29 _x15 _x35 _x4 _x22
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c488 h h4 _x4 t _x15 h0 _x10
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p false 2 4 := fun t => c16517 h t _x6 _x39 _x27 _x17 _x10 _x29 _x15 _x35 _x4 _x22
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c407 h _x27 _x22 t _x35 h8 h6
  have h10 : ¬ p true 2 3 := fun t => c155 h _x27 _x22 _x29 t h8 h6
  have h11 : ¬ p true 2 6 := fun t => c159 h _x27 _x22 _x29 h2 h8 t
  have h12 : ¬ p true 1 2 := fun t => c147 h _x27 _x22 t h8 h2 _x39
  have h13 : ¬ p true 0 2 := fun t => c165 h t _x22 _x29 _x39 h6 h8
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h15 : ¬ p false 1 4 := fun t => c130 h h4 _x4 t h0 h14 _x17
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c13066 h _x6 _x29 h13 h16 h1 h9 t)
  have h18 : ¬ p true 5 6 := fun t => c825 h h16 _x29 _x39 t _x35 h8
  have h19 : ¬ p true 3 5 := fun t => c507 h _x27 _x22 _x29 t h17 h6
  exact c1555 h h13 h12 h10 h11 h3 h9 h19 h18
theorem c16519 (_x27 : p true 0 6) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c488 h h2 _x4 t _x15 h0 _x10
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 4 := fun t => c16511 h t _x27 _x17 _x10 _x29 _x15 _x35 _x4 h5
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p false 3 6 := fun t => c16512 h t _x27 _x17 _x10 _x29 _x15 _x35 _x4 _x1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c16518 h t h9 _x27 _x17 _x10 _x29 _x15 _x35 _x4 h5)
  have h11 : ¬ p false 4 5 := fun t => c482 h h10 _x4 t _x10 h0 _x15
  have h12 : ¬ p false 0 3 := fun t => c362 h h10 t _x17 _x10 h0 _x15
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p true 1 5 := fun t => c555 h _x27 h14 _x29 t h13 h4
  have h16 : ¬ p true 3 5 := fun t => c507 h _x27 h5 _x29 t h13 h4
  have h17 : ¬ p true 1 2 := fun t => c387 h _x27 h5 t _x35 h13 h4
  have h18 : ¬ p true 0 2 := fun t => c651 h _x27 t _x35 h13 h7 h9
  have h19 : ¬ p true 2 3 := fun t => c675 h _x27 h14 t _x35 h13 h4
  have h20 : ¬ p true 5 6 := fun t => c503 h _x27 h5 _x29 h7 h13 t
  have h21 : ¬ p true 2 6 := fun t => c687 h _x27 h14 h7 h13 _x35 t
  exact c1555 h h18 h17 h19 h21 h1 h15 h16 h20
theorem c16520 (_x17 : p false 3 5) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c16519 h t _x17 _x10 _x29 _x15 _x35 _x4 _x1
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 _x29)
  exact c362 h h2 h3 _x17 _x10 h0 _x15
theorem c16521 (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c16488 h t _x14 _x25 _x1)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c16510 h t _x14 _x25 _x1)
  have h9 : ¬ p false 4 6 := fun t => c488 h h7 h1 t h4 h0 h8
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 3 5 := fun t => c16520 h t h8 _x1 h5 h4 h3 h1
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h11 t h5)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h11 t h5)
  have h15 : ¬ p true 4 5 := fun t => c507 h h13 h2 h5 h12 t h10
  have h16 : ¬ p false 4 5 := fun t => c482 h h14 h1 t h8 h0 h4
  exact c19 h h16 h15
theorem c16522 (_x18 : p false 3 6) (_x32 : p true 1 6) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 5 := fun t => c772 h _x8 h0 _x14 t _x20 _x18
  have h2 : ¬ p false 0 2 := fun t => c648 h _x4 t _x14 _x17 _x18 _x20
  have h3 : ¬ p false 1 4 := fun t => c768 h t h0 _x14 _x17 _x18 _x20
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  exact c455 h _x27 h5 _x35 h4 h6 _x32
theorem c16523 (_x3 : p false 0 3) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 _x17 _x14 h0 t
  have h2 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 h0 _x14 t
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  exact c399 h _x27 _x22 h3 h4 _x35 _x36
theorem c16524 (_x20 : p false 4 6) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 6 := fun t => c766 h t h0 _x14 _x17 _x16 _x20
  have h2 : ¬ p true 1 6 := fun t => c16522 h _x18 t _x20 _x35 _x27 _x17 _x8 _x14 _x4
  exact c11 h h1 h2
theorem c16525 (_x16 : p false 3 4) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : ¬ p false 0 3 := fun t => c16523 h t _x35 _x27 h1 _x17 _x8 h4 h3 h2
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c289 h h6 h2 _x31 _x35 h1 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c138 h t h3 _x16 _x8 h0 h4
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 4 6 := fun t => c16524 h t _x16 h8 _x35 _x27 _x17 _x8 h4 h3
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c407 h _x27 h2 _x31 _x35 t h12
  have h14 : ¬ p true 1 4 := fun t => c403 h h10 h2 t h12 h1 _x35
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : ¬ p false 1 6 := fun t => c830 h t h16 h15 h4 _x17 h8
  have h18 : ¬ p false 5 6 := fun t => c774 h h16 h0 h4 t h8 _x16
  have h19 : ¬ p false 0 2 := fun t => c102 h h3 t h4 _x17 _x8 h16
  exact c1129 h _x1 h19 h5 h9 h17 _x15 h11 h18
theorem c16526 (_x35 : p true 2 5) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 3 := fun t => c16523 h t _x35 _x27 h1 _x17 _x8 h2 h3 h4
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c289 h h6 h4 _x31 _x35 h1 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c16525 h t _x35 _x27 _x15 _x17 _x8 _x31 _x25 _x1
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c61 h h6 h4 _x31 _x35 t h10
  have h12 : ¬ p true 4 5 := fun t => c687 h _x27 h6 h10 t _x35 h1
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : ¬ p false 0 5 := fun t => c134 h t h3 h13 h0 _x8 _x17
  have h16 : ¬ p false 1 6 := fun t => c758 h t h0 h13 h14 _x17 h8
  have h17 : ¬ p false 0 2 := fun t => c72 h h3 t h0 _x8 _x17 h14
  have h18 : ¬ p false 5 6 := fun t => c760 h _x8 h0 h13 h14 t h8
  have h19 : ¬ p false 4 6 := fun t => c772 h _x8 h0 h2 h14 t h8
  exact c1129 h _x1 h17 h5 h15 h16 _x15 h19 h18
theorem c16527 (_x18 : p false 3 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 5 := fun t => c772 h _x8 h0 _x14 t _x20 _x18
  have h2 : ¬ p false 0 2 := fun t => c648 h _x4 t _x14 _x17 _x18 _x20
  have h3 : ¬ p false 1 4 := fun t => c768 h t h0 _x14 _x17 _x18 _x20
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h7 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 h4 t _x36
  have h8 : ¬ p true 5 6 := fun t => c401 h h5 _x22 h6 h4 t _x36
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  exact c764 h _x8 h0 h9 _x20 h10 _x17
theorem c16528 (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 3 := fun t => c128 h h2 t _x17 h1 h0 _x9
  have h4 : ¬ p false 0 2 := fun t => c102 h h2 t h1 _x17 _x8 _x9
  exact c1130 h _x1 h4 h3 _x5 _x11 _x15 _x18 _x21
theorem c16529 (_x40 : p true 4 5) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 _x40 t _x36
  have h1 : ¬ p true 1 2 := fun t => c13892 h _x40 _x22 _x42 _x32 _x26 _x31 _x36 _x27 _x29 t
  have h2 : ¬ p true 0 2 := fun t => c401 h t _x22 _x30 _x40 _x42 _x36
  have h3 : ¬ p true 0 3 := fun t => c521 h t _x22 _x30 _x40 _x42 _x39
  have h4 : ¬ p true 3 5 := fun t => c519 h _x27 _x22 _x30 _x40 t _x39
  exact c1461 h h2 h1 h0 _x35 h3 _x29 _x37 h4
theorem c16530 (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p false 3 6 := fun t => c16527 h t _x20 _x27 h5 _x17 h4 _x31 h3 h2 h1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c16526 h t _x27 _x15 _x17 h4 _x31 _x25 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 0 5 := fun t => c138 h t h2 h9 h4 h0 h3
  have h11 : ¬ p false 5 6 := fun t => c776 h h4 h0 h3 t _x20 h9
  have h12 : ¬ p false 1 6 := fun t => c766 h t h0 h3 _x17 h9 _x20
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h16 : ¬ p false 1 4 := fun t => c16528 h t h12 h11 h10 h6 _x15 _x17 h4 _x25 _x1
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c16529 h t h17 h15 h14 h13 _x37 h7 h8 _x27 h5 _x29 _x31 h1
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c108 h h2 t h4 h0 h3 h19
  have h21 : ¬ p false 0 2 := fun t => c72 h h2 t h0 h4 _x17 h19
  exact c1130 h _x1 h21 h20 h10 h12 _x15 h6 h11
theorem c16531 (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 5 := fun t => c138 h t h2 _x16 _x8 h0 h1
  have h4 : ¬ p false 5 6 := fun t => c776 h _x8 h0 h1 t _x20 _x16
  have h5 : ¬ p false 1 6 := fun t => c766 h t h0 h1 _x17 _x16 _x20
  exact c1130 h _x1 _x2 _x3 h3 h5 _x15 _x18 h4
theorem c16532 (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c16528 h _x9 _x11 t _x5 _x18 _x15 _x17 _x8 _x25 _x1)
  have h5 : ¬ p true 2 4 := fun t => c181 h _x24 h2 h3 h1 t _x37
  have h6 : ¬ p false 2 4 := fun t => c764 h _x8 h0 t _x20 h4 _x17
  exact c13 h h6 h5
theorem c16533 (_x5 : ¬ p false 0 5) (_x28 : ¬ p true 1 2) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x35 : ¬ p true 2 5) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 0 2 := fun t => c72 h h4 t h0 h5 _x17 h6
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c173 h h8 h2 t _x37 h1 h3
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h12 : ¬ p false 0 3 := fun t => c108 h h4 t h5 h0 h11 h6
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c16532 h t _x5 h10 h13 _x37 _x18 _x20 _x15 _x17 h5 _x25 _x1)
  have h16 : ¬ p false 2 4 := fun t => c810 h h15 h5 _x17 h11 t _x20
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c181 h h13 h2 t h3 h17 _x37
  have h19 : ¬ p true 5 6 := fun t => c685 h h14 h13 _x37 h17 h3 t
  exact c1337 h _x28 _x29 h9 h18 _x35 _x38 _x40 h19
theorem c16534 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 5 := fun t => c16526 h t _x27 _x15 _x17 h1 _x31 _x25 _x1
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 3 6 := fun t => c16527 h t _x20 _x27 h3 _x17 h1 _x31 h4 h5 h6
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16530 h t _x20 _x27 _x15 _x17 _x29 _x31 _x25 _x1)
  have h10 : ¬ p true 4 5 := fun t => c531 h _x27 h6 _x31 t h9 h8
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c108 h h5 t h1 h0 h4 h11
  have h13 : ¬ p false 0 2 := fun t => c72 h h5 t h0 h1 _x17 h11
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h16 : ¬ p true 3 5 := fun t => c293 h h15 h6 _x31 t h8 h3
  have h17 : ¬ p true 1 4 := fun t => c173 h h15 h6 t h9 h8 h3
  have h18 : ¬ p true 1 2 := fun t => c14513 h h3 _x31 h4 _x20 _x27 _x25 h14 h17 h9 _x29 t
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c16533 h t h18 h16 h10 h9 h7 _x20 h2 _x15 _x17 _x29 _x25 _x1)
  have h20 : ¬ p false 2 4 := fun t => c134 h h19 h5 t h0 h1 _x17
  have h21 : ¬ p false 1 6 := fun t => c486 h h19 h5 _x20 t h0 h4
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  exact c181 h h14 h6 h23 h3 h22 h9
theorem c16535 (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 5 := fun t => c138 h t _x4 h2 h1 h0 _x14
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 _x40 t _x36
  have h6 : ¬ p true 0 2 := fun t => c413 h t _x22 _x31 _x40 _x41 _x36
  have h7 : ¬ p true 1 2 := fun t => c391 h h4 _x22 t _x36 _x41 _x40
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : ¬ p false 1 4 := fun t => c102 h _x4 h8 _x14 _x17 h1 t
  have h10 : ¬ p false 1 6 := fun t => c198 h _x4 h8 h0 t _x18 h2
  have h11 : ¬ p false 5 6 := fun t => c654 h _x4 h8 _x14 t _x18 h2
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : ¬ p true 3 6 := fun t => c16529 h _x40 h12 h13 h14 h4 _x37 t _x35 _x27 _x36 _x29 _x31 _x22
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c1460 h h6 h7 h5 _x35 t _x29 _x37 h15)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c1457 h h6 h7 h5 _x35 _x29 _x37 t h15)
  exact c575 h _x27 h16 h17 _x40 h12 h13
theorem c16536 (_x37 : ¬ p true 3 4) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16534 h t _x27 _x15 _x17 _x29 _x31 _x25 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 2 5 := fun t => c16526 h t _x27 _x15 _x17 h3 _x31 _x25 _x1
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 0 5 := fun t => c138 h t h7 h9 h3 h0 h6
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c16535 h t _x37 _x18 h2 h4 _x27 h5 _x17 _x29 _x31 h6 h7 h8
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c108 h h7 t h3 h0 h6 h13
  have h15 : ¬ p false 0 2 := fun t => c72 h h7 t h0 h3 _x17 h13
  have h16 : ¬ p false 1 6 := fun t => c770 h t h0 h6 h13 h9 _x18
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c1129 h _x1 h15 h14 h10 h16 _x15 h1 t)
  have h19 : ¬ p true 1 4 := fun t => c463 h h11 h17 h5 h2 t _x31
  have h20 : ¬ p false 1 4 := fun t => c774 h t h0 h6 h18 _x18 h9
  exact c9 h h20 h19
theorem c16537 (_x40 : p true 4 5) (_x26 : p true 0 5) (_x37 : p true 3 4) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 3 5 := fun t => c527 h _x27 h1 _x31 t _x37 _x41
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p true 2 4 := fun t => c411 h _x27 h1 _x31 _x40 t _x36
  have h7 : ¬ p true 3 6 := fun t => c531 h _x27 h1 _x31 _x40 _x37 t
  have h8 : ¬ p true 0 2 := fun t => c413 h t h1 _x31 _x40 _x41 _x36
  have h9 : ¬ p true 1 2 := fun t => c391 h _x26 h1 t _x36 _x41 _x40
  have h10 : ¬ p true 2 3 := fun t => c741 h _x27 _x26 _x40 _x37 t _x36
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c1459 h h8 h9 h6 _x35 t _x29 h2 h7)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h15 : ¬ p true 5 6 := fun t => c537 h h12 h1 _x31 t _x41 _x37
  have h16 : ¬ p true 1 6 := fun t => c569 h _x26 h12 _x37 _x41 t _x31
  have h17 : ¬ p false 1 4 := fun t => c102 h h5 h13 h4 _x17 h3 t
  have h18 : ¬ p false 4 5 := fun t => c72 h h5 h13 h0 h3 _x17 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h21 : ¬ p false 0 3 := fun t => c704 h h5 t _x18 h19 h4 h11
  have h22 : ¬ p false 3 4 := fun t => c654 h h5 h13 h4 h19 _x18 t
  exact c15189 h h14 h5 h17 h22 h11 _x18 h20 h19 h18 _x1 h13 h21 h3
theorem c16538 (_x26 : p true 0 5) (_x37 : p true 3 4) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 3 5 := fun t => c527 h _x27 h1 _x31 t _x37 _x41
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p true 4 5 := fun t => c16537 h t _x26 _x37 _x18 _x41 _x35 _x27 _x36 _x17 _x29 _x31 _x25 _x1
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c108 h h5 t h3 h0 h4 h7
  have h9 : ¬ p false 0 2 := fun t => c72 h h5 t h0 h3 _x17 h7
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h12 : ¬ p true 5 6 := fun t => c537 h h10 h1 _x31 t _x41 _x37
  have h13 : ¬ p true 1 2 := fun t => c153 h h10 h1 t _x36 _x41 _x37
  have h14 : ¬ p true 1 6 := fun t => c569 h _x26 h10 _x37 _x41 t _x31
  have h15 : ¬ p true 1 4 := fun t => c463 h _x26 h11 _x36 _x41 t _x31
  exact c1337 h h13 _x29 h15 h14 _x35 h2 h6 h12
theorem c16539 (_x18 : p false 3 6) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16534 h t _x27 _x15 _x17 _x29 _x31 _x25 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 2 5 := fun t => c16526 h t _x27 _x15 _x17 h3 _x31 _x25 _x1
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16536 h t _x18 _x27 _x15 _x17 _x29 _x31 _x25 _x1)
  have h10 : ¬ p true 0 5 := fun t => c16538 h t h9 _x18 h2 h4 _x27 h5 _x17 _x29 _x31 _x25 _x1
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c138 h h11 h7 t h3 h0 h6
  have h13 : ¬ p false 0 6 := fun t => c374 h t h11 h6 h0 h3 _x18
  have h14 : ¬ p false 2 4 := fun t => c134 h h11 h7 t h0 h3 _x17
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c411 h _x27 h8 _x31 t h15 h5
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c108 h h7 t h3 h0 h6 h17
  have h19 : ¬ p false 0 2 := fun t => c72 h h7 t h0 h3 _x17 h17
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c1030 h _x1 h19 h18 h13 t h14 h12 h1)
  have h22 : ¬ p true 5 6 := fun t => c537 h h20 h8 _x31 t h2 h9
  have h23 : ¬ p false 5 6 := fun t => c588 h h11 h7 h21 h3 _x18 t
  exact c21 h h23 h22
theorem c16540 (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 5 := fun t => c138 h t _x4 h2 h1 h0 _x14
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 _x40 t _x36
  have h6 : ¬ p true 0 2 := fun t => c413 h t _x22 _x31 _x40 _x41 _x36
  have h7 : ¬ p true 1 2 := fun t => c391 h h4 _x22 t _x36 _x41 _x40
  have h8 : ¬ p true 0 3 := fun t => c533 h t _x22 _x31 _x40 _x41 _x39
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c1461 h h6 h7 h5 _x35 h8 _x29 _x37 t)
  have h11 : ¬ p false 1 4 := fun t => c102 h _x4 h9 _x14 _x17 h1 t
  have h12 : ¬ p true 1 4 := fun t => c519 h _x27 _x22 t _x40 h10 _x39
  exact c9 h h11 h12
theorem c16541 (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c16539 h t _x27 _x15 _x17 _x29 _x31 _x25 _x1
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p false 4 6 := fun t => c16534 h t _x27 _x15 _x17 _x29 _x31 _x25 _x1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 5 := fun t => c16526 h t _x27 _x15 _x17 h5 _x31 _x25 _x1
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : ¬ p false 0 5 := fun t => c138 h t h9 h11 h5 h0 h8
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c16540 h t _x37 h2 h4 h6 _x27 h7 _x17 _x29 _x31 h8 h9 h10
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c108 h h9 t h5 h0 h8 h15
  have h17 : ¬ p false 0 2 := fun t => c72 h h9 t h0 h5 _x17 h15
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c1131 h _x1 h17 h16 h12 t _x15 h1 h3)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c1127 h _x1 h17 h16 h12 _x15 h1 h3 t)
  have h22 : ¬ p true 1 4 := fun t => c583 h h13 h18 h2 h4 t _x31
  have h23 : ¬ p true 1 2 := fun t => c369 h h13 h18 h2 h7 t _x31
  have h24 : ¬ p true 3 5 := fun t => c293 h h19 h10 _x31 t h2 h7
  have h25 : ¬ p false 2 3 := fun t => c742 h h20 h0 t h11 h15 h21
  have h26 : ¬ p false 2 4 := fun t => c754 h h20 h0 t h11 _x17 h21
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h28 : p true 2 4 := Classical.byContradiction (fun t => c13 h h26 t)
  have h29 : ¬ p true 5 6 := fun t => c295 h h18 h10 _x31 t h7 h27
  have h30 : ¬ p true 1 6 := fun t => c187 h h18 h10 t h4 h28 h27
  exact c1337 h h23 _x29 h22 h30 h6 h24 h14 h29
theorem c16542 (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 2 5 := fun t => c16526 h t _x27 _x15 _x17 h2 _x31 _x25 _x1
  have h7 : ¬ p false 4 6 := fun t => c16534 h t _x27 _x15 _x17 _x29 _x31 _x25 _x1
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 3 6 := fun t => c16539 h t _x27 _x15 _x17 _x29 _x31 _x25 _x1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16541 h t _x27 _x15 _x17 _x29 _x31 _x25 _x1)
  have h12 : ¬ p true 3 5 := fun t => c527 h _x27 h5 _x31 t h11 h8
  have h13 : ¬ p true 4 5 := fun t => c531 h _x27 h5 _x31 t h11 h10
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c108 h h4 t h2 h0 h3 h14
  have h16 : ¬ p false 0 2 := fun t => c72 h h4 t h0 h2 _x17 h14
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h19 : ¬ p true 5 6 := fun t => c537 h h17 h5 _x31 t h8 h11
  have h20 : ¬ p true 1 2 := fun t => c153 h h17 h5 t h1 h8 h11
  have h21 : ¬ p true 1 4 := fun t => c173 h h18 h5 t h11 h10 h1
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c1337 h h20 _x29 h21 t h6 h12 h13 h19)
  have h23 : ¬ p true 2 4 := fun t => c181 h h17 h5 h22 h1 t h11
  have h24 : ¬ p true 0 5 := fun t => c569 h t h17 h11 h8 h22 _x31
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  exact c134 h h26 h4 h25 h0 h2 _x17
theorem c16543 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : ¬ p false 0 5 := fun t => c374 h _x6 t h1 h0 _x8 _x18
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 2 4 := fun t => c254 h _x6 h4 t h0 _x8 _x18
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 4 5 := fun t => c772 h _x8 h0 h1 t _x20 _x18
  have h9 : ¬ p false 0 2 := fun t => c648 h h4 t h1 _x17 _x18 _x20
  have h10 : ¬ p false 1 4 := fun t => c768 h t h0 h1 _x17 _x18 _x20
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h12 : ¬ p true 1 6 := fun t => c419 h h3 h7 t _x36 h6 h11
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c766 h h13 h0 h1 _x17 t _x20
  have h15 : ¬ p false 0 3 := fun t => c364 h _x6 t _x17 h1 h0 h13
  exact c1036 h _x1 h9 h15 h2 h10 h5 h14 h8
theorem c16544 (_x18 : p false 3 6) (_x6 : p false 0 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 2 4 := fun t => c254 h _x6 h2 t h0 _x8 _x18
  have h5 : ¬ p false 0 5 := fun t => c374 h _x6 t h1 h0 _x8 _x18
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h8 : ¬ p false 4 6 := fun t => c16543 h t _x18 _x6 _x36 _x17 _x8 _x25 _x1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 1 6 := fun t => c12123 h t _x36 h1 h2 _x17 _x31 h3 h9 _x8 _x6
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c449 h h7 t h6 h9 h11 _x31
  have h13 : ¬ p true 4 5 := fun t => c419 h h7 h3 h11 _x36 h6 t
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  exact c72 h h2 h14 h0 _x8 _x17 h15
theorem c16545 (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 5 6 := fun t => c776 h _x8 h0 h2 t _x20 _x16
  have h5 : ¬ p false 1 6 := fun t => c766 h t h0 h2 _x17 _x16 _x20
  have h6 : ¬ p false 0 2 := fun t => c646 h _x6 t h2 _x17 _x16 _x20
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h8 : ¬ p false 1 4 := fun t => c16528 h t h5 h4 _x5 _x18 _x15 _x17 _x8 _x25 _x1
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h10 : ¬ p true 1 4 := fun t => c401 h h9 h3 t _x40 h7 h1
  exact c9 h h8 h10
theorem c16546 (_x5 : ¬ p false 0 5) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p false 3 4 := fun t => c16545 h t _x5 _x40 _x20 _x18 _x6 _x15 _x17 _x8 _x25 _x1
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c539 h h4 h3 t h0 h6 _x40
  have h8 : ¬ p true 0 2 := fun t => c659 h h4 t h1 h0 h6 _x40
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  exact c334 h _x6 h10 h2 _x17 _x8 h9
theorem c16547 (_x40 : p true 4 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 3 6 := fun t => c16544 h t _x6 h1 _x17 _x8 _x31 _x25 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c16546 h t _x40 _x20 h2 _x6 _x15 _x17 _x8 _x25 _x1)
  have h8 : ¬ p false 3 4 := fun t => c138 h h7 h5 t _x8 h0 h4
  have h9 : ¬ p false 2 4 := fun t => c134 h h7 h5 t h0 _x8 _x17
  have h10 : ¬ p false 1 6 := fun t => c486 h h7 h5 _x20 t h0 h4
  have h11 : ¬ p false 1 4 := fun t => c614 h _x6 h7 _x17 _x8 t _x20
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h15 : ¬ p true 2 3 := fun t => c861 h h14 _x31 _x40 h12 t h1
  have h16 : ¬ p true 0 3 := fun t => c181 h t h6 h14 h1 h13 h12
  have h17 : ¬ p true 0 2 := fun t => c185 h t h6 h14 h3 h12 h13
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h21 : ¬ p false 5 6 := fun t => c628 h h5 h20 h18 _x17 t _x20
  have h22 : ¬ p false 4 5 := fun t => c108 h h5 h19 _x8 h0 h4 t
  exact c1812 h h11 h9 h8 h22 h10 _x15 h2 h21
theorem c16548 (_x20 : p false 4 6) (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 3 6 := fun t => c16544 h t _x6 h1 _x17 _x8 _x31 _x25 _x1
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p true 4 5 := fun t => c16547 h t _x20 _x6 _x15 _x17 _x8 _x31 _x25 _x1
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c108 h h4 t _x8 h0 h3 h6
  have h8 : ¬ p false 0 2 := fun t => c72 h h4 t h0 _x8 _x17 h6
  have h9 : ¬ p false 1 6 := fun t => c604 h _x6 h4 h6 _x17 _x8 t
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h11 : ¬ p false 3 4 := fun t => c16531 h t h8 h7 h2 _x20 _x15 _x17 _x8 _x25 _x1
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h15 : ¬ p true 1 4 := fun t => c221 h h10 h12 h1 h13 t h14
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c16532 h h9 t h16 h10 h14 h2 _x20 _x15 _x17 _x8 _x25 _x1)
  exact c494 h _x6 h17 h3 h0 h16 _x20
theorem c16549 (_x26 : p true 0 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c539 h _x26 _x22 _x32 _x39 t _x40
  have h1 : ¬ p true 2 4 := fun t => c419 h _x26 _x22 _x32 _x36 t _x40
  have h2 : ¬ p true 1 2 := fun t => c391 h _x26 _x22 t _x36 _x41 _x40
  have h3 : ¬ p true 2 5 := fun t => c403 h _x26 _x22 _x30 _x41 _x36 t
  have h4 : ¬ p true 3 5 := fun t => c523 h _x26 _x22 _x30 _x41 _x39 t
  exact c1461 h _x23 h2 h1 h3 _x24 _x29 h0 h4
theorem c16550 (_x40 : p true 4 5) (_x41 : p true 4 6) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 1 6 := fun t => c12123 h t h1 _x14 _x4 _x17 _x31 _x22 _x41 h2 _x6
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 0 2 := fun t => c413 h t _x22 _x31 _x40 _x41 h1
  have h7 : ¬ p true 0 3 := fun t => c533 h t _x22 _x31 _x40 _x41 h5
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : ¬ p false 1 4 := fun t => c102 h _x4 h8 _x14 _x17 h2 t
  have h10 : ¬ p false 4 5 := fun t => c72 h _x4 h8 h0 h2 _x17 t
  have h11 : ¬ p false 5 6 := fun t => c310 h _x6 h8 h0 h2 _x17 t
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h13 : ¬ p true 0 5 := fun t => c16549 h t h12 h7 h6 _x40 h4 _x41 h5 h1 _x29 _x22
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c138 h h14 _x4 t h2 h0 _x14
  have h16 : ¬ p false 2 4 := fun t => c134 h h14 _x4 t h0 h2 _x17
  exact c1812 h h9 h16 h15 h10 h3 _x15 _x18 h11
theorem c16551 (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 0 6 := fun t => c16542 h t _x15 _x17 _x29 _x31 _x25 _x1
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c16544 h t h7 h5 _x17 h1 _x31 _x25 _x1
  have h9 : ¬ p false 4 6 := fun t => c16548 h t h7 _x15 _x17 h1 _x31 _x25 _x1
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 1 6 := fun t => c12123 h t h5 h2 h3 _x17 _x31 h4 h10 h1 h7
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c16550 h t h10 h8 h7 _x15 _x17 _x29 _x31 h2 h3 h4
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c108 h h3 t h1 h0 h2 h14
  have h16 : ¬ p false 0 2 := fun t => c72 h h3 t h0 h1 _x17 h14
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c1131 h _x1 h16 h15 t h11 _x15 h8 h9)
  have h19 : ¬ p false 3 4 := fun t => c138 h h18 h3 t h1 h0 h2
  have h20 : ¬ p false 2 4 := fun t => c134 h h18 h3 t h0 h1 _x17
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  exact c181 h h17 h4 h12 h5 h22 h21
theorem c16552 (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c648 h _x4 t _x14 _x17 _x18 _x20
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 2 6 := fun t => c16527 h _x18 _x20 _x27 t _x17 h3 _x31 _x14 _x4 _x22
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : ¬ p true 2 5 := fun t => c16524 h _x20 h5 _x18 t _x27 _x17 h3 _x14 _x4
  have h7 : ¬ p false 5 6 := fun t => c776 h h3 h0 _x14 t _x20 h5
  have h8 : ¬ p false 1 6 := fun t => c766 h t h0 _x14 _x17 h5 _x20
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : ¬ p true 1 2 := fun t => c13523 h h9 _x40 h2 _x31 _x22 h10 _x27 _x29 t
  have h12 : ¬ p true 2 4 := fun t => c443 h _x27 h2 t _x30 _x31 h9
  have h13 : ¬ p true 3 6 := fun t => c521 h _x24 _x22 _x30 _x40 h9 t
  have h14 : ¬ p true 3 5 := fun t => c575 h _x27 _x24 t _x40 _x30 h10
  exact c1437 h h11 h12 h6 h4 _x29 _x37 h14 h13
theorem c16553 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c16551 h t _x17 _x29 _x31 _x25 _x1)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 1 4 := fun t => c812 h t h2 _x17 h3 h1 _x20
  have h7 : ¬ p false 0 3 := fun t => c692 h h4 t _x17 h3 h1 _x20
  have h8 : ¬ p false 4 5 := fun t => c784 h h2 h0 h1 _x20 t _x17
  have h9 : ¬ p false 0 2 := fun t => c648 h h4 t h3 _x17 _x18 _x20
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16552 h t h12 h11 h10 _x20 _x18 _x27 _x17 _x29 _x31 h3 h4 h5)
  have h15 : ¬ p true 2 3 := fun t => c69 h h13 h5 _x31 h12 h14 t
  have h16 : ¬ p true 5 6 := fun t => c563 h _x27 h11 h14 h10 _x31 t
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 2 4 := fun t => c764 h h2 h0 t _x20 h18 _x17
  have h20 : ¬ p false 3 4 := fun t => c776 h h2 h0 h3 h18 _x20 t
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c1036 h _x1 h9 h7 t h6 h19 h20 h8)
  exact c728 h h21 h4 _x20 _x18 h17 h3
theorem c16554 (_x36 : p true 2 6) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16553 h t _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 0 2 := fun t => c413 h t h6 _x31 _x40 h2 _x36
  have h8 : ¬ p true 2 4 := fun t => c411 h _x27 h6 _x31 _x40 t _x36
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : ¬ p false 1 4 := fun t => c102 h h5 h9 h4 _x17 h3 t
  have h12 : ¬ p false 0 5 := fun t => c134 h t h5 h10 h0 h3 _x17
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : ¬ p true 2 5 := fun t => c399 h _x27 h6 h13 _x40 t _x36
  have h16 : ¬ p true 3 4 := fun t => c16538 h h14 t _x18 h2 h15 _x27 _x36 _x17 _x29 _x31 _x25 _x1
  exact c16535 h _x40 h16 _x18 h2 h15 _x27 _x36 _x17 _x29 _x31 h4 h5 h6
theorem c16555 (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c571 h _x27 _x24 t _x31 _x30 _x41
  have h1 : ¬ p true 3 6 := fun t => c533 h _x24 _x22 _x31 _x40 _x41 t
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c16397 h _x32 _x40 t _x23 _x36 _x30 _x26 _x34 _x41 _x27 _x31 _x29 _x22)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c1442 h _x23 _x34 t _x36 _x29 _x37 h0 h1)
  exact c387 h _x27 _x22 h2 h3 _x40 _x41
theorem c16556 (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c533 h _x24 _x22 _x31 _x40 _x41 t
  have h1 : ¬ p true 3 5 := fun t => c571 h _x27 _x24 t _x31 _x30 _x41
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c16555 h t _x24 _x23 _x32 _x30 _x37 _x26 _x36 _x40 _x41 _x27 _x29 _x31 _x22)
  have h3 : ¬ p true 1 2 := fun t => c383 h _x27 _x22 t h2 _x40 _x42
  have h4 : ¬ p true 2 5 := fun t => c423 h _x26 _x22 _x32 _x41 h2 t
  exact c1447 h _x23 h3 h4 _x36 _x29 _x37 h1 h0
theorem c16557 (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x22 : p true 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c16397 h _x32 _x40 t _x23 _x36 _x30 _x26 _x34 _x41 _x27 _x31 _x29 _x22)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c13465 h _x24 _x30 _x23 _x36 t _x34 _x40 _x22 _x27 _x37 _x29)
  exact c387 h _x27 _x22 h0 h1 _x40 _x41
theorem c16558 (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c16556 h t _x23 _x32 _x42 _x30 _x37 _x26 _x36 _x40 _x41 _x27 _x29 _x31 _x22
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c16557 h t h0 _x23 _x32 _x30 _x37 _x26 _x36 _x40 _x41 _x27 _x29 _x31 _x22)
  have h2 : ¬ p true 1 2 := fun t => c383 h _x27 _x22 t h1 _x40 _x42
  have h3 : ¬ p true 2 5 := fun t => c423 h _x26 _x22 _x32 _x41 h1 t
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c1451 h _x23 h2 h3 _x36 h0 _x29 _x37 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c1450 h _x23 h2 h3 _x36 h0 _x29 _x37 t)
  exact c519 h _x27 _x22 _x30 _x40 h4 h5
theorem c16559 (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c533 h _x24 _x22 _x31 _x40 _x41 t
  have h1 : ¬ p true 3 5 := fun t => c571 h _x27 _x24 t _x31 _x30 _x41
  exact c1437 h _x28 _x34 _x35 _x36 _x29 _x37 h1 h0
theorem c16560 (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c16559 h t _x34 _x28 _x35 _x30 _x37 _x36 _x40 _x41 _x27 _x29 _x31 _x22
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1440 h _x28 _x34 _x35 _x36 h0 _x29 _x37 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1441 h _x28 _x34 _x35 _x36 h0 _x29 _x37 t)
  exact c519 h _x27 _x22 _x30 _x40 h2 h1
theorem c16561 (_x32 : p true 1 6) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c16558 h t _x32 _x22 _x42 _x30 _x37 _x26 _x36 _x40 _x41 _x27 _x29 _x31)
  have h1 : ¬ p true 2 5 := fun t => c425 h h0 _x22 _x32 _x41 _x40 t
  have h2 : ¬ p true 1 2 := fun t => c435 h _x27 h0 t _x31 _x40 _x41
  have h3 : ¬ p true 2 4 := fun t => c443 h _x27 h0 t _x30 _x31 _x42
  exact c16560 h h3 h2 _x22 h1 _x30 _x37 _x36 _x40 _x41 _x27 _x29 _x31
theorem c16562 (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 _x14 _x17 h2 t
  have h4 : ¬ p false 5 6 := fun t => c666 h _x4 _x2 _x15 t _x17 h1
  have h5 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 h0 t _x18 h1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c16561 h h8 h7 _x22 _x31 h6 _x37 _x26 _x36 _x40 _x41 _x27 _x29
theorem c16563 (_x9 : p false 1 4) (_x28 : ¬ p true 1 2) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 5 6 := fun t => c774 h _x9 h0 _x14 t _x18 h1
  have h3 : ¬ p false 0 3 := fun t => c128 h _x4 t _x17 _x14 h0 _x9
  have h4 : ¬ p false 1 6 := fun t => c838 h t _x9 h1 _x17 _x14 _x15
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h8 : ¬ p true 2 4 := fun t => c429 h _x23 _x22 h7 h5 _x40 t
  have h9 : ¬ p true 3 6 := fun t => c533 h h6 _x22 _x31 _x40 _x41 t
  have h10 : ¬ p true 3 5 := fun t => c545 h h6 _x22 h7 _x41 _x40 t
  have h11 : ¬ p true 2 5 := fun t => c425 h _x23 _x22 h7 _x41 _x40 t
  exact c1437 h _x28 h8 h11 _x36 _x29 _x37 h10 h9
theorem c16564 (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 2 6 := fun t => c16554 h t _x40 _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h3 : ¬ p false 4 6 := fun t => c16553 h t _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c16551 h t _x17 _x29 _x31 _x25 _x1)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 0 6 := fun t => c718 h t h8 h10 _x17 h7 h5
  have h12 : ¬ p false 0 2 := fun t => c16562 h t _x37 h1 h2 _x40 h4 _x18 _x27 h5 _x17 _x29 _x31 h7 h8 h9
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c435 h _x27 h13 t _x31 _x40 h4
  have h15 : ¬ p false 1 4 := fun t => c16563 h t h14 h13 _x37 h2 _x40 h4 _x18 h5 _x17 _x29 _x31 h7 h8 h9
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c451 h _x27 h13 t _x31 h16 h4
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c16560 h t h14 h9 h17 h16 _x37 h2 _x40 h4 _x27 _x29 _x31)
  have h19 : ¬ p true 1 6 := fun t => c449 h h1 h13 h18 h4 t _x31
  have h20 : ¬ p true 5 6 := fun t => c417 h h13 h9 _x31 t h4 h18
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : ¬ p false 4 5 := fun t => c770 h h21 h0 h7 t h10 _x18
  have h24 : ¬ p false 2 4 := fun t => c802 h h21 h6 h10 t h7 h22
  exact c1024 h _x1 h12 _x5 h11 h15 h24 h23 h3
theorem c16565 (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x22 : p true 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c16397 h _x32 _x40 t _x23 _x36 _x30 _x26 _x34 _x41 _x27 _x31 _x29 _x22)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1444 h _x23 _x34 t _x36 _x24 _x29 _x38 _x39)
  exact c387 h _x27 _x22 h0 h1 _x40 _x41
theorem c16566 (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c16565 h t _x24 _x32 _x23 _x30 _x38 _x39 _x26 _x36 _x40 _x41 _x27 _x29 _x31 _x22)
  have h1 : ¬ p true 2 5 := fun t => c423 h _x26 _x22 _x32 _x41 h0 t
  have h2 : ¬ p true 1 2 := fun t => c501 h _x27 _x26 _x40 h0 t _x32
  exact c1449 h _x23 h2 h1 _x36 _x24 _x29 _x38 _x39
theorem c16567 (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c527 h _x27 _x22 _x31 t _x37 _x41
  have h1 : ¬ p true 3 6 := fun t => c531 h _x27 _x22 _x31 _x40 _x37 t
  have h2 : ¬ p true 0 3 := fun t => c567 h _x27 t _x37 _x40 _x31 _x32
  exact c16566 h h2 _x32 _x22 _x23 _x30 h0 h1 _x26 _x36 _x40 _x41 _x27 _x29 _x31
theorem c16568 (_x23 : ¬ p true 0 2) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : ¬ p false 1 4 := fun t => c102 h h2 _x2 h3 _x17 h1 t
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p false 4 5 := fun t => c72 h h2 _x2 h0 h1 _x17 t
  have h7 : ¬ p false 4 6 := fun t => c16553 h t _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16564 h t _x5 _x40 _x18 _x27 _x17 _x29 _x31 _x25 _x1)
  have h11 : ¬ p true 3 5 := fun t => c527 h _x27 h9 _x31 t h10 h8
  have h12 : ¬ p true 3 6 := fun t => c531 h _x27 h9 _x31 _x40 h10 t
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h14 : ¬ p true 2 6 := fun t => c16554 h t _x40 _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h15 : ¬ p true 1 6 := fun t => c16567 h t _x23 h5 h10 h13 h14 _x40 h8 _x27 _x29 _x31 h9
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c334 h t _x2 h3 _x17 h1 h16
  have h18 : ¬ p false 3 4 := fun t => c198 h h2 _x2 h0 h16 _x18 t
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c1018 h _x1 t _x5 h17 h4 h18 h6 h7)
  have h20 : ¬ p false 5 6 := fun t => c320 h h19 _x2 h0 h16 t _x17
  have h21 : ¬ p false 2 4 := fun t => c246 h h2 h19 _x18 h16 h0 t
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h24 : ¬ p true 0 3 := fun t => c537 h t h9 _x31 h22 h8 h10
  have h25 : ¬ p true 1 2 := fun t => c383 h _x27 h9 t h23 _x40 h22
  have h26 : ¬ p true 2 5 := fun t => c395 h _x27 h9 h5 h23 t h22
  exact c1449 h _x23 h25 h26 h14 h24 _x29 h11 h12
theorem c16569 (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c567 h _x27 t _x37 _x40 _x31 _x32
  have h1 : ¬ p true 2 4 := fun t => c447 h _x27 _x23 t _x40 _x31 _x32
  exact c1439 h _x28 h1 _x35 _x36 h0 _x29 _x38 _x39
theorem c16570 (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16553 h t _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16564 h t _x5 _x40 _x18 _x27 _x17 _x29 _x31 _x25 _x1)
  have h5 : ¬ p true 3 5 := fun t => c527 h _x27 h3 _x31 t h4 h2
  have h6 : ¬ p true 3 6 := fun t => c531 h _x27 h3 _x31 _x40 h4 t
  have h7 : ¬ p true 2 6 := fun t => c16554 h t _x40 _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 1 4 := fun t => c102 h h10 _x2 h9 _x17 h8 t
  have h12 : ¬ p false 4 5 := fun t => c72 h h10 _x2 h0 h8 _x17 t
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c16568 h t _x2 _x5 _x40 _x18 _x27 _x17 _x29 _x31 _x25 _x1)
  have h15 : ¬ p true 1 2 := fun t => c435 h _x27 h14 t _x31 _x40 h2
  have h16 : ¬ p true 2 5 := fun t => c451 h _x27 h14 t _x31 h13 h2
  have h17 : ¬ p true 1 6 := fun t => c16569 h t h16 h15 h14 h5 h6 h4 h7 _x40 _x27 _x29 _x31
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 0 6 := fun t => c334 h t _x2 h9 _x17 h8 h18
  have h20 : ¬ p false 3 4 := fun t => c198 h h10 _x2 h0 h18 _x18 t
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c1018 h _x1 t _x5 h19 h11 h20 h12 h1)
  have h22 : ¬ p false 5 6 := fun t => c320 h h21 _x2 h0 h18 t _x17
  have h23 : ¬ p false 2 4 := fun t => c246 h h10 h21 _x18 h18 h0 t
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  exact c443 h _x27 h14 h25 h13 _x31 h24
theorem c16571 (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x40 : p true 4 5) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 2 3 := fun t => c69 h h2 h1 _x31 _x40 _x37 t
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 0 3 := fun t => c128 h h7 t _x17 h6 h0 _x9
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c567 h _x27 h9 _x37 _x40 _x31 t
  have h11 : ¬ p true 5 6 := fun t => c537 h h9 h1 _x31 t h5 _x37
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : ¬ p false 3 4 := fun t => c838 h h12 _x9 t _x17 h6 _x15
  exact c12239 h h12 _x2 _x8 h13 h14 h4 _x5 _x17 h8 _x15 _x1 _x20
theorem c16572 (_x34 : ¬ p true 2 4) (_x11 : p false 1 6) (_x35 : ¬ p true 2 5) (_x9 : ¬ p false 1 4) (_x28 : ¬ p true 1 2) (_x2 : ¬ p false 0 2) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x36 : ¬ p true 2 6) (_x20 : ¬ p false 4 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c1439 h _x28 _x34 _x35 _x36 t _x29 _x38 _x39)
  have h7 : ¬ p false 0 6 := fun t => c710 h t h3 h5 h2 _x17 _x18
  have h8 : ¬ p false 4 5 := fun t => c758 h _x11 h0 h5 t _x17 _x18
  have h9 : ¬ p true 5 6 := fun t => c537 h h6 h4 _x31 t h1 _x37
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c1023 h _x1 _x2 _x5 h7 _x9 t h8 _x20)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  exact c754 h _x11 h0 h5 h10 _x17 h11
theorem c16573 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 6 := fun t => c718 h t h2 _x16 _x17 h1 _x15
  have h4 : ¬ p false 4 5 := fun t => c742 h _x11 h0 _x12 _x16 t _x21
  have h5 : ¬ p false 2 4 := fun t => c754 h _x11 h0 t _x16 _x17 _x21
  exact c1024 h _x1 _x2 _x5 h3 _x9 h5 h4 _x20
theorem c16574 (_x5 : ¬ p false 0 5) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 6 := fun t => c16554 h t _x40 _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h2 : ¬ p false 4 6 := fun t => c16553 h t _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c16551 h t _x17 _x29 _x31 _x25 _x1)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16564 h t _x5 _x40 _x18 _x27 _x17 _x29 _x31 _x25 _x1)
  have h10 : ¬ p true 3 6 := fun t => c531 h _x27 h8 _x31 _x40 h9 t
  have h11 : ¬ p true 3 5 := fun t => c527 h _x27 h8 _x31 t h9 h3
  have h12 : ¬ p false 0 2 := fun t => c16570 h t _x5 _x40 _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c435 h _x27 h13 t _x31 _x40 h3
  have h15 : ¬ p true 2 3 := fun t => c69 h h13 h8 _x31 _x40 h9 t
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c16571 h t h12 h9 _x5 _x40 h2 _x27 h4 _x17 h5 _x31 _x25 _x1
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c451 h _x27 h13 t _x31 h18 h3
  have h20 : ¬ p true 1 6 := fun t => c16569 h t h19 h14 h13 h11 h10 h9 h1 _x40 _x27 _x29 _x31
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c16572 h t h21 h19 h17 h14 h12 h11 h10 h9 _x5 h1 h2 _x18 _x17 _x29 _x31 _x25 _x1)
  have h23 : ¬ p true 5 6 := fun t => c417 h h13 h8 _x31 t h3 h22
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h25 : ¬ p false 3 4 := fun t => c16573 h t h24 h21 h17 h16 h12 _x5 h2 h4 _x17 _x25 _x1
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c12239 h h21 h12 h5 h24 h25 h16 _x5 _x17 t h4 _x1 h2)
  have h27 : ¬ p false 4 5 := fun t => c108 h h7 h26 h5 h0 h6 t
  have h28 : ¬ p false 2 4 := fun t => c246 h h7 h26 _x18 h21 h0 t
  have h29 : ¬ p false 0 6 := fun t => c364 h t h26 _x17 h6 h0 h21
  exact c1024 h _x1 h12 _x5 h29 h17 h28 h27 h2
theorem c16575 (_x2 : p false 0 2) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t h0 h1 _x17
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c407 h _x27 _x22 _x31 t h3 _x41
  have h5 : ¬ p true 3 5 := fun t => c527 h _x27 _x22 _x31 t _x37 _x41
  have h6 : ¬ p true 3 6 := fun t => c531 h _x27 _x22 _x31 _x40 _x37 t
  have h7 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 _x14 _x17 h1 t
  have h8 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 h0 h1 _x18 t
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : ¬ p true 0 3 := fun t => c537 h t _x22 _x31 h10 _x41 _x37
  have h12 : ¬ p true 0 2 := fun t => c443 h _x27 t h3 h9 _x31 h10
  have h13 : ¬ p true 1 2 := fun t => c383 h _x27 _x22 t h3 _x40 h10
  exact c1449 h h12 h13 h4 _x36 h11 _x29 h5 h6
theorem c16576 (_x40 : p true 4 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16553 h t _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c16551 h t _x17 _x29 _x31 _x25 _x1)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 2 6 := fun t => c16554 h t _x40 _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c16574 h t _x40 _x18 _x27 _x17 _x29 _x31 _x25 _x1)
  have h10 : ¬ p false 3 4 := fun t => c720 h h9 h6 t _x18 h3 h5
  have h11 : ¬ p false 0 6 := fun t => c374 h t h9 h5 h0 h4 _x18
  have h12 : ¬ p false 2 4 := fun t => c134 h h9 h6 t h0 h4 _x17
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : ¬ p false 0 2 := fun t => c16575 h t h13 h9 h8 _x40 h2 _x18 _x27 _x17 _x29 _x31 h5 h6 h7
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c69 h h16 h7 _x31 _x40 h13 t
  have h18 : ¬ p true 5 6 := fun t => c417 h h16 h7 _x31 t h2 h14
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : ¬ p false 1 4 := fun t => c130 h h9 h6 t h0 h19 _x17
  have h22 : ¬ p false 0 3 := fun t => c348 h h9 t h4 h0 h3 h20
  exact c1030 h _x1 h15 h22 h11 h21 h12 h10 h1
theorem c16577 (_x37 : ¬ p true 3 4) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x30 : p true 1 4) (_x19 : p false 4 5) (_x41 : p true 4 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c700 h _x4 t _x18 _x15 _x14 _x19
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 0 5 := fun t => c138 h t _x4 h4 h3 h0 _x14
  have h6 : ¬ p false 1 6 := fun t => c770 h t h0 _x14 _x19 h4 _x18
  have h7 : ¬ p false 5 6 := fun t => c788 h h3 h0 _x15 t _x19 h4
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h11 : ¬ p true 2 6 := fun t => c463 h h8 _x23 t _x41 _x30 _x31
  have h12 : ¬ p true 3 6 := fun t => c583 h h8 h2 t _x41 _x30 _x31
  have h13 : ¬ p true 2 4 := fun t => c449 h h8 _x23 t _x41 h9 _x31
  have h14 : ¬ p true 1 2 := fun t => c433 h h8 _x23 t _x30 _x41 h10
  exact c1437 h h14 h13 _x35 h11 _x29 _x37 _x38 h12
theorem c16578 (_x18 : p false 3 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c16551 h t _x17 _x29 _x31 _x25 _x1)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 4 6 := fun t => c16553 h t _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c16576 h t _x18 _x27 _x17 _x29 _x31 _x25 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c700 h h4 t _x18 h1 h3 h9
  have h11 : ¬ p false 1 4 := fun t => c780 h t h0 h1 _x18 _x17 h9
  have h12 : ¬ p false 0 2 := fun t => c660 h h4 t h1 _x18 _x17 h9
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h16 : ¬ p true 3 5 := fun t => c571 h _x27 h13 t _x31 h14 h7
  have h17 : ¬ p true 2 5 := fun t => c451 h _x27 h15 t _x31 h14 h7
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16577 h t h17 h16 h15 h14 h9 h7 _x18 h1 _x29 _x31 h3 h4)
  have h19 : ¬ p true 5 6 := fun t => c537 h h13 h5 _x31 t h7 h18
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c788 h h2 h0 h1 h20 h9 t
  have h22 : ¬ p false 2 4 := fun t => c760 h h2 h0 t h9 h20 _x18
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c1035 h _x1 h12 h10 t h11 h22 h21 h6)
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c1030 h _x1 h12 h10 t h11 h22 h21 h6)
  exact c374 h h24 h23 h3 h0 h2 _x18
theorem c16579 (_x20 : p false 4 6) (_x39 : p true 3 6) (_x27 : p true 0 6) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c812 h t _x8 _x17 _x14 _x15 _x20
  have h2 : ¬ p false 0 3 := fun t => c692 h _x4 t _x17 _x14 _x15 _x20
  have h3 : ¬ p false 4 5 := fun t => c784 h _x8 h0 _x15 _x20 t _x17
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h7 : ¬ p true 5 6 := fun t => c521 h h5 _x22 h4 h6 t _x39
  have h8 : ¬ p true 3 4 := fun t => c531 h _x27 _x22 _x31 h6 t _x39
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  exact c776 h _x8 h0 _x14 h9 _x20 h10
theorem c16580 (_x2 : p false 0 2) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x27 : p true 0 6) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c531 h _x27 _x22 _x31 _x40 t _x39
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c533 h t _x22 _x31 _x40 _x41 _x39
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 5 6 := fun t => c666 h _x4 _x2 _x15 t _x17 h1
  have h5 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t h3 h1
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c16561 h h7 h6 _x22 _x31 _x30 h0 _x26 t _x40 _x41 _x27 _x29)
  have h9 : ¬ p true 0 2 := fun t => c413 h t _x22 _x31 _x40 _x41 h8
  exact c16549 h _x26 _x30 h2 h9 _x40 h7 _x41 _x39 h8 _x29 _x22
theorem c16581 (_x40 : p true 4 5) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c16551 h t _x17 _x29 _x31 _x25 _x1)
  have h6 : ¬ p false 3 6 := fun t => c16578 h t _x27 _x17 _x29 _x31 _x25 _x1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c16579 h t h7 _x27 h5 _x17 h4 _x31 h3 h2 h1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c531 h _x27 h1 _x31 _x40 t h7
  have h11 : ¬ p true 0 3 := fun t => c533 h t h1 _x31 _x40 h9 h7
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : ¬ p false 0 5 := fun t => c138 h t h2 h12 h4 h0 h3
  have h15 : ¬ p false 0 6 := fun t => c718 h t h2 h12 _x17 h3 h5
  have h16 : ¬ p false 1 4 := fun t => c128 h h2 h13 _x17 h3 h0 t
  have h17 : ¬ p false 4 5 := fun t => c108 h h2 h13 h4 h0 h3 t
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h20 : ¬ p false 0 2 := fun t => c16580 h t h19 h18 _x40 h9 h7 _x27 h5 _x17 _x29 _x31 h2 h1
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c1024 h _x1 h20 h14 h15 h16 t h17 h8)
  have h23 : ¬ p true 2 6 := fun t => c413 h h21 h1 _x31 _x40 h9 t
  have h24 : ¬ p true 1 2 := fun t => c435 h _x27 h21 t _x31 _x40 h9
  have h25 : ¬ p true 2 5 := fun t => c451 h _x27 h21 t _x31 h19 h9
  have h26 : ¬ p false 5 6 := fun t => c696 h h2 h13 _x17 t h5 h22
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c16560 h t h24 h1 h25 h19 h10 h23 _x40 h9 _x27 _x29 _x31)
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c21 h h26 t)
  exact c417 h h21 h1 _x31 h28 h9 h27
theorem c16582 (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : ¬ p false 0 3 := fun t => c108 h h1 t _x8 h0 h2 _x19
  have h4 : ¬ p false 0 5 := fun t => c138 h t h1 _x16 _x8 h0 h2
  have h5 : ¬ p false 1 6 := fun t => c806 h t _x8 _x16 _x19 h2 _x15
  have h6 : ¬ p false 5 6 := fun t => c788 h _x8 h0 _x15 t _x19 _x16
  exact c1128 h _x1 _x2 h3 h4 h5 _x18 _x20 h6
theorem c16583 (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x20 : ¬ p false 4 6) (_x39 : p true 3 6) (_x27 : p true 0 6) (_x15 : p false 2 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 1 4 := fun t => c583 h _x26 _x24 _x39 h2 t _x31
  have h5 : ¬ p true 1 6 := fun t => c569 h _x26 _x24 _x37 h2 t _x31
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : ¬ p true 1 2 := fun t => c14569 h _x26 _x42 _x20 _x27 _x4 _x24 h4 _x37 _x29 t
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c1337 h h7 _x29 h4 h5 t _x38 _x40 _x42)
  have h9 : ¬ p false 2 3 := fun t => c800 h h6 h3 t _x15 h0 h1
  have h10 : ¬ p true 2 3 := fun t => c731 h _x27 _x26 h8 t _x37 h2
  exact c12 h h9 h10
theorem c16584 (_x27 : p true 0 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c16551 h t _x17 _x29 _x31 _x25 _x1)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 6 := fun t => c16578 h t _x27 _x17 _x29 _x31 _x25 _x1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c16579 h t h7 _x27 h1 _x17 h2 _x31 h3 h4 h5
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c16581 h t _x27 _x17 _x29 _x31 _x25 _x1
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c108 h h4 t h2 h0 h3 h11
  have h13 : ¬ p false 0 2 := fun t => c72 h h4 t h0 h2 _x17 h11
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p false 3 4 := fun t => c16582 h t h13 h11 h8 h6 h1 h2 _x25 _x1
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c527 h _x27 h5 _x31 t h16 h9
  have h18 : ¬ p true 5 6 := fun t => c537 h h14 h5 _x31 t h9 h16
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p true 0 5 := fun t => c16583 h t h18 h17 h16 h14 h10 h8 h7 _x27 h1 _x29 _x31 h4
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c134 h h21 h4 t h0 h2 _x17
  have h23 : ¬ p false 0 6 := fun t => c378 h t h21 _x17 h2 h0 h1
  have h24 : ¬ p false 1 4 := fun t => c468 h h21 h4 t h0 h1 h19
  exact c1030 h _x1 h13 h12 h23 h24 h22 h15 h8
theorem c16585 (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 2 4 := fun t => c254 h _x6 h2 t h0 _x8 _x18
  have h4 : ¬ p false 0 2 := fun t => c648 h h2 t h1 _x17 _x18 _x20
  exact c1036 h _x1 h4 _x3 _x5 _x9 h3 _x16 _x19
theorem c16586 (_x20 : p false 4 6) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c378 h _x6 t _x17 _x8 h0 _x15
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : ¬ p false 3 4 := fun t => c718 h _x6 h3 t _x17 h4 _x15
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 1 4 := fun t => c812 h t _x8 _x17 h4 _x15 _x20
  have h9 : ¬ p false 0 3 := fun t => c692 h h3 t _x17 h4 _x15 _x20
  have h10 : ¬ p false 4 5 := fun t => c784 h _x8 h0 _x15 _x20 t _x17
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h12 : ¬ p false 3 6 := fun t => c16585 h t h10 h9 h8 _x20 h1 h5 _x6 _x17 _x8 _x25 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c517 h h2 h7 h11 h6 h13 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c764 h _x8 h0 t _x20 h15 _x17
  have h17 : ¬ p false 0 2 := fun t => c310 h _x6 t h0 _x8 _x17 h15
  exact c1036 h _x1 h17 h9 h1 h8 h16 h5 h10
theorem c16587 (_x2 : p false 0 2) (_x34 : p true 2 4) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x37 : p true 3 4) (_x6 : p false 0 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 _x14 _x17 h1 t
  have h3 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 h0 h1 _x17 t
  have h4 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 h0 h1 _x17 t
  have h5 : ¬ p false 1 6 := fun t => c334 h _x6 _x2 _x14 _x17 h1 t
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h10 : ¬ p true 0 3 := fun t => c537 h t _x22 _x31 h8 _x41 _x37
  have h11 : ¬ p true 3 6 := fun t => c517 h _x26 _x22 h6 _x37 t h8
  have h12 : ¬ p true 0 2 := fun t => c429 h t _x22 h9 h8 h7 _x34
  have h13 : ¬ p true 1 2 := fun t => c13334 h t h9 _x34 _x41 h8 _x31 _x26 _x37
  have h14 : ¬ p true 3 5 := fun t => c543 h _x26 _x22 h9 _x41 _x37 t
  have h15 : ¬ p true 2 5 := fun t => c423 h _x26 _x22 h9 _x41 _x34 t
  exact c1449 h h12 h13 h15 _x36 h10 _x29 h14 h11
theorem c16588 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c16551 h t _x17 _x29 _x31 _x25 _x1)
  have h3 : ¬ p true 0 6 := fun t => c16584 h t _x17 _x29 _x31 _x25 _x1
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c16586 h t h4 h2 _x17 h1 _x25 _x1
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c378 h h4 t _x17 h1 h0 h2
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h11 : ¬ p false 3 4 := fun t => c718 h h4 h9 t _x17 h10 h2
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p true 2 6 := fun t => c16544 h _x18 h4 t _x17 h1 _x31 _x25 _x1
  have h15 : ¬ p false 2 4 := fun t => c254 h h4 h9 t h0 h1 _x18
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p false 0 2 := fun t => c16587 h t h16 h14 h6 h8 h12 h4 _x17 _x29 _x31 h10 h9 h13
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c417 h h18 h13 _x31 t h6 h16
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 0 3 := fun t => c346 h h4 t h1 h0 h10 h20
  have h22 : ¬ p false 1 4 := fun t => c586 h h4 h9 t h1 _x17 h20
  exact c1035 h _x1 h17 h21 h7 h22 h15 h11 h5
theorem c16589 (_x2 : p false 0 2) (_x39 : p true 3 6) (_x26 : p true 0 5) (_x37 : p true 3 4) (_x6 : p false 0 6) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 _x14 _x17 _x8 t
  have h2 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 h0 _x8 _x17 t
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  exact c517 h _x26 _x22 h3 _x37 _x39 h4
theorem c16590 (_x9 : p false 1 4) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x6 : p false 0 6) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c128 h _x4 t _x17 _x14 h0 _x9
  have h2 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 h0 _x14 t
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  exact c537 h h3 _x22 _x31 h4 _x41 _x37
theorem c16591 (_x17 : p false 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c16551 h t _x17 _x29 _x31 _x25 _x1)
  have h6 : ¬ p true 0 6 := fun t => c16584 h t _x17 _x29 _x31 _x25 _x1
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c718 h h7 h3 t _x17 h2 h5
  have h9 : ¬ p false 0 5 := fun t => c378 h h7 t _x17 h1 h0 h5
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h12 : ¬ p false 4 6 := fun t => c16586 h t h7 h5 _x17 h1 _x25 _x1
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p false 3 6 := fun t => c16588 h t _x17 _x29 _x31 _x25 _x1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p false 1 4 := fun t => c16590 h t h13 h10 h7 _x17 _x31 h2 h3 h4
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c517 h h11 h4 h17 h10 h15 t
  have h19 : ¬ p true 0 3 := fun t => c583 h h11 t h15 h13 h17 _x31
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  exact c346 h h7 h21 h1 h0 h2 h20
theorem c16592 (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p false 3 5 := fun t => c16591 h t _x29 h4 _x25 _x1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 4 6 := fun t => c413 h h2 h9 h4 h1 t _x36
  have h11 : ¬ p true 2 4 := fun t => c411 h _x27 h9 h4 h1 t _x36
  have h12 : ¬ p true 1 4 := fun t => c401 h h2 h9 t h1 h3 _x36
  have h13 : ¬ p true 3 6 := fun t => c293 h h2 h9 h4 h6 t _x36
  have h14 : ¬ p true 2 3 := fun t => c291 h _x27 h9 h4 h6 t _x36
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c1655 h t _x29 h14 h13 _x25 h12 h11 h10)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h17 : ¬ p true 1 6 := fun t => c341 h h15 h2 _x36 t h4 h6
  have h18 : ¬ p false 0 6 := fun t => c254 h t h8 h16 h0 h7 _x18
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1078 h _x1 _x2 t h18 _x10 h5 _x19 _x21)
  exact c246 h h8 h20 _x18 h19 h0 h16
theorem c16593 (_x18 : p false 3 6) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 5 6 := fun t => c776 h h2 h0 h1 t _x20 _x16
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p false 3 5 := fun t => c16591 h t _x29 h4 _x25 _x1
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 0 2 := fun t => c192 h h6 t h0 h2 _x18 _x20
  have h8 : ¬ p false 4 5 := fun t => c772 h h2 h0 h1 t _x20 _x18
  have h9 : ¬ p true 2 6 := fun t => c16592 h t h8 h7 _x18 h3 _x27 _x29 _x10 _x25 _x1
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c228 h h6 t h2 h0 h10 _x20
  have h12 : ¬ p false 0 6 := fun t => c258 h t h6 _x16 h2 h0 h10
  exact c1078 h _x1 h7 h11 h12 _x10 h5 h8 h3
theorem c16594 (_x41 : ¬ p true 4 6) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x26 : p true 0 5) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9457 h _x28 _x33 _x23 _x27 _x39 _x35 _x25 _x31 t _x41 _x26)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1510 h _x23 _x28 _x33 _x35 _x25 t _x37 _x41)
  exact c519 h _x27 _x22 h1 h0 _x38 _x39
theorem c16595 (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x18 : ¬ p false 3 6) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 0 6 := fun t => c190 h t _x2 h0 _x8 h1 _x20
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 0 5 := fun t => c138 h t h4 h1 _x8 h0 _x14
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p true 0 2 := fun t => c293 h t _x22 h8 h7 h3 h9
  have h11 : ¬ p true 2 3 := fun t => c291 h _x27 _x22 h8 h7 t h9
  have h12 : ¬ p true 1 2 := fun t => c271 h h6 _x22 t h9 h3 h7
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : ¬ p false 1 6 := fun t => c204 h h4 _x2 h13 _x8 t _x20
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c1876 h h5 _x10 _x17 t h2 h14 _x15 _x18)
  have h17 : ¬ p false 0 3 := fun t => c108 h h4 t _x8 h0 _x14 h16
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c301 h h18 _x22 h15 h9 t h7
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c16594 h t h19 h12 h11 h10 h3 h6 _x37 _x27 h7 h8 _x25 _x22)
  have h21 : ¬ p true 4 5 := fun t => c545 h h18 _x22 h15 h20 t h7
  exact c8354 h h10 h12 h3 h15 h18 h21 h19 _x25 h8 h20 h6
theorem c16596 (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x26 : p true 0 5) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 2 := fun t => c293 h t _x22 _x31 _x38 _x39 _x36
  have h1 : ¬ p true 2 3 := fun t => c291 h _x27 _x22 _x31 _x38 t _x36
  have h2 : ¬ p true 1 2 := fun t => c271 h _x26 _x22 t _x36 _x39 _x38
  have h3 : ¬ p true 2 5 := fun t => c301 h _x24 _x22 _x32 _x36 t _x38
  exact c1510 h h0 h2 h1 h3 _x25 _x30 _x37 _x41
theorem c16597 (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x26 : p true 0 5) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 3 := fun t => c303 h _x26 _x22 _x32 _x39 t _x35
  exact c16377 h _x39 _x37 _x26 _x40 h0 _x32 _x36 _x24 _x31 _x35 _x25 _x22
theorem c16598 (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 2 := fun t => c10171 h t _x30 _x35 _x37 _x23 _x38 _x25 _x42 _x22 _x39 _x41 _x26
  exact c1500 h _x23 h0 _x35 _x36 _x25 _x30 _x37 _x41
theorem c16599 (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 4 := fun t => c519 h _x27 _x22 t _x40 _x38 _x39
  have h1 : ¬ p true 2 6 := fun t => c16596 h t h0 _x41 _x32 _x24 _x39 _x26 _x37 _x27 _x38 _x31 _x25 _x22
  have h2 : ¬ p true 2 5 := fun t => c16597 h t h1 _x40 _x32 _x24 _x39 _x26 _x37 _x31 _x25 _x22
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c16598 h t h2 h1 h0 _x41 _x39 _x42 _x26 _x37 _x38 _x25 _x22)
  have h4 : ¬ p true 1 2 := fun t => c315 h _x27 h3 t _x31 _x38 _x39
  have h5 : ¬ p true 2 3 := fun t => c297 h h3 _x22 _x31 _x42 _x39 t
  exact c5023 h _x37 _x25 h0 h1 _x38 _x22 h5 _x32 h4 _x24 h2
theorem c16600 (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c9455 h _x23 _x36 _x26 _x27 _x39 t _x25 _x31 _x40 _x41)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1504 h _x23 _x28 t _x36 _x25 _x30 _x40 _x41)
  exact c303 h _x26 _x22 _x32 _x39 h1 h0
theorem c16601 (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c16599 h t _x41 _x32 _x24 _x39 _x42 _x26 _x37 _x27 _x38 _x31 _x25 _x22
  have h1 : ¬ p true 2 6 := fun t => c16596 h t _x30 _x41 _x32 _x24 _x39 _x26 _x37 _x27 _x38 _x31 _x25 _x22
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c16600 h t h1 _x30 _x28 h0 _x41 _x32 _x39 _x26 _x27 _x31 _x25 _x22)
  have h3 : ¬ p true 2 5 := fun t => c305 h h2 _x22 _x32 _x39 _x38 t
  have h4 : ¬ p true 2 3 := fun t => c297 h h2 _x22 _x31 _x42 _x39 t
  exact c1491 h _x28 h4 h3 h1 _x25 _x30 _x37 h0
theorem c16602 (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 2 := fun t => c293 h t _x22 _x31 _x38 _x39 _x36
  have h1 : ¬ p true 2 3 := fun t => c291 h _x27 _x22 _x31 _x38 t _x36
  have h2 : ¬ p true 2 5 := fun t => c301 h _x24 _x22 _x32 _x36 t _x38
  exact c9457 h _x28 h1 h0 _x27 _x39 h2 _x25 _x31 _x40 _x41 _x26
theorem c16603 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x26 : p true 0 5) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 6 := fun t => c16602 h t _x28 _x40 _x41 _x32 _x24 _x39 _x26 _x27 _x38 _x31 _x25 _x22
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c9455 h _x23 h0 _x26 _x27 _x39 t _x25 _x31 _x40 _x41)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c16383 h _x37 _x40 _x23 _x28 _x38 t h0 _x24 _x27 _x31 _x25)
  exact c303 h _x26 _x22 _x32 _x39 h2 h1
theorem c16604 (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 1 6 := fun t => c218 h h0 _x2 _x15 t _x8 h1
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c16599 h t _x41 h3 _x24 _x39 _x42 _x26 _x37 _x27 _x38 _x31 _x25 _x22
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 1 2 := fun t => c13509 h _x42 _x25 _x26 _x24 h5 _x2 _x31 _x22 h3 _x15 _x27 _x37 _x8 t
  have h7 : ¬ p true 2 6 := fun t => c16602 h t h6 h4 _x41 h3 _x24 _x39 _x26 _x27 _x38 _x31 _x25 _x22
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c16603 h t h6 h4 _x41 h3 _x24 _x39 _x26 _x37 _x27 _x38 _x31 _x25 _x22)
  have h9 : ¬ p true 2 5 := fun t => c305 h h8 _x22 h3 _x39 _x38 t
  have h10 : ¬ p true 2 3 := fun t => c297 h h8 _x22 _x31 _x42 _x39 t
  exact c1488 h h6 h10 h9 h7 _x25 _x37 h4 _x41
theorem c16605 (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 2 := fun t => c293 h t _x22 _x31 _x38 _x39 _x36
  have h1 : ¬ p true 2 3 := fun t => c291 h _x27 _x22 _x31 _x38 t _x36
  have h2 : ¬ p true 2 5 := fun t => c301 h _x24 _x22 _x32 _x36 t _x38
  exact c1511 h h0 _x28 h1 h2 _x25 _x30 _x37 _x40
theorem c16606 (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1506 h _x23 _x28 t _x36 _x25 _x30 _x37 _x40)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1501 h _x23 _x28 t _x36 _x25 _x30 _x37 _x40)
  exact c359 h _x27 _x24 h0 h1 _x31 _x32
theorem c16607 (_x2 : p false 0 2) (_x18 : ¬ p false 3 6) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 5 6 := fun t => c776 h _x8 h0 _x14 t _x20 h2
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 0 5 := fun t => c138 h t h5 h2 _x8 h0 _x14
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c16595 h t _x2 _x18 _x37 _x20 _x27 _x17 _x8 _x10 _x14 _x25 _x22)
  have h11 : ¬ p false 0 3 := fun t => c228 h h5 t _x8 h0 h10 _x20
  have h12 : ¬ p false 1 6 := fun t => c218 h h5 _x2 h10 t _x8 h2
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c16604 h t h13 h10 _x2 h1 h4 h7 _x37 _x27 h8 _x8 h9 _x25 _x22)
  have h16 : ¬ p true 1 4 := fun t => c523 h h7 _x22 t h15 h1 h8
  have h17 : ¬ p true 4 5 := fun t => c545 h h13 _x22 h14 h15 t h8
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p true 1 2 := fun t => c13509 h h4 _x25 h7 h13 h18 _x2 h9 _x22 h14 h10 _x27 _x37 _x8 t
  have h20 : ¬ p true 2 6 := fun t => c16605 h t h19 h17 h16 h14 h13 h1 _x37 _x27 h8 h9 _x25 _x22
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c16606 h t h20 h19 h17 h16 h14 h13 _x37 _x27 h9 _x25)
  have h22 : ¬ p true 2 5 := fun t => c305 h h21 _x22 h14 h1 h8 t
  have h23 : ¬ p true 2 3 := fun t => c297 h h21 _x22 h9 h4 h1 t
  exact c1491 h h19 h23 h22 h20 _x25 h16 _x37 h17
theorem c16608 (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 3 5 := fun t => c16591 h t _x29 h1 _x25 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 5 6 := fun t => c776 h h4 h0 h5 t _x20 h8
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p false 3 6 := fun t => c16593 h t h8 _x20 _x27 _x29 _x10 _x25 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p false 0 2 := fun t => c16607 h t h11 _x37 _x20 _x27 h2 h4 _x10 h5 _x25 h7
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c293 h h14 h7 h1 h3 h12 t
  have h16 : ¬ p true 1 2 := fun t => c315 h _x27 h14 t h1 h3 h12
  have h17 : ¬ p true 2 3 := fun t => c297 h h14 h7 h1 h10 h12 t
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : ¬ p false 0 3 := fun t => c228 h h6 t h4 h0 h18 _x20
  have h21 : ¬ p false 0 6 := fun t => c258 h t h6 h8 h4 h0 h18
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c1078 h _x1 h13 h20 h21 _x10 h2 t h9)
  have h24 : ¬ p false 1 6 := fun t => c794 h t h4 h19 h5 h23 _x20
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h26 : ¬ p true 2 5 := fun t => c305 h h14 h7 h25 h12 h3 t
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c5023 h _x37 _x25 t h15 h3 h7 h17 h25 h16 h22 h26)
  have h28 : ¬ p true 4 6 := fun t => c571 h _x27 h22 h3 h1 h27 t
  have h29 : ¬ p true 4 5 := fun t => c575 h _x27 h22 h3 t h27 h25
  exact c1488 h h16 h17 h26 h15 _x25 _x37 h29 h28
theorem c16609 (_x36 : p true 2 6) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16608 h t _x20 _x27 _x29 _x10 _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 2 := fun t => c192 h h2 t h0 h3 _x18 _x20
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h9 : ¬ p false 4 5 := fun t => c772 h h3 h0 h8 t _x20 _x18
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c69 h h5 h7 h6 h10 h1 t
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p true 3 6 := fun t => c531 h _x27 h7 h6 h10 h1 t
  have h14 : ¬ p false 3 5 := fun t => c16591 h t _x29 h6 _x25 _x1
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c65 h h5 h7 h6 h15 h1 t
  have h17 : ¬ p true 4 6 := fun t => c527 h _x27 h7 h6 h15 h1 t
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c16592 h _x36 h9 h4 _x18 t _x27 _x29 _x10 _x25 _x1)
  have h19 : ¬ p false 0 3 := fun t => c676 h h2 t h12 h8 h18 _x20
  have h20 : ¬ p false 1 4 := fun t => c796 h t h3 h12 h8 h18 _x20
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h23 : ¬ p true 5 6 := fun t => c563 h _x27 h21 h1 h22 h6 t
  have h24 : ¬ p true 1 6 := fun t => c567 h _x27 h21 h1 h10 h6 t
  have h25 : ¬ p true 2 5 := fun t => c687 h _x27 h21 h1 h10 t _x36
  have h26 : ¬ p true 1 2 := fun t => c81 h h21 h5 t h6 h10 h1
  exact c1587 h h26 h11 h16 h25 h24 h13 h17 h23
theorem c16610 (_x18 : p false 3 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 3 5 := fun t => c16591 h t _x29 h1 _x25 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16608 h t _x20 _x27 _x29 _x10 _x25 _x1)
  have h6 : ¬ p true 4 6 := fun t => c527 h _x27 h4 h1 h3 h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 0 2 := fun t => c192 h h9 t h0 h7 _x18 _x20
  have h11 : ¬ p false 4 5 := fun t => c772 h h7 h0 h8 t _x20 _x18
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : ¬ p true 2 4 := fun t => c65 h h12 h4 h1 h3 h5 t
  have h15 : ¬ p true 3 6 := fun t => c531 h _x27 h4 h1 h13 h5 t
  have h16 : ¬ p true 2 3 := fun t => c69 h h12 h4 h1 h13 h5 t
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : ¬ p false 0 6 := fun t => c254 h t h9 h17 h0 h7 _x18
  have h20 : ¬ p true 2 6 := fun t => c16609 h t _x18 _x20 _x27 _x29 _x10 _x25 _x1
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h22 : ¬ p false 0 3 := fun t => c228 h h9 t h7 h0 h21 _x20
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c1078 h _x1 h10 h22 h19 _x10 h2 h11 t)
  have h25 : ¬ p true 1 6 := fun t => c567 h _x27 h23 h5 h13 h1 t
  have h26 : ¬ p true 1 2 := fun t => c81 h h23 h12 t h1 h13 h5
  have h27 : ¬ p false 1 4 := fun t => c796 h t h7 h18 h8 h24 _x20
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c9 h h27 t)
  have h29 : ¬ p true 2 5 := fun t => c53 h h12 h4 h28 h5 h3 t
  have h30 : ¬ p true 5 6 := fun t => c515 h _x27 h4 h28 h5 h3 t
  exact c1587 h h26 h16 h14 h29 h25 h15 h6 h30
theorem c16611 (_x36 : p true 2 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16608 h t _x20 _x27 _x29 _x10 _x25 _x1)
  have h7 : ¬ p false 3 6 := fun t => c16610 h t _x20 _x27 _x29 _x10 _x25 _x1
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c531 h _x27 h4 h5 t h6 h8
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c108 h h1 t h3 h0 h2 h10
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c16591 h t _x29 h5 _x25 _x1
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c527 h _x27 h4 h5 h14 h6 t
  have h16 : ¬ p true 0 2 := fun t => c293 h t h4 h5 h14 h8 _x36
  have h17 : ¬ p true 2 3 := fun t => c291 h _x27 h4 h5 h14 t _x36
  have h18 : ¬ p true 1 2 := fun t => c363 h _x27 h12 h14 h5 t _x36
  have h19 : ¬ p true 2 5 := fun t => c289 h h12 h4 h5 t _x36 h8
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h22 : ¬ p true 0 5 := fun t => c9457 h h18 h17 h16 _x27 h8 h19 _x25 h5 h9 h15 t
  have h23 : ¬ p false 1 6 := fun t => c204 h h1 h20 h21 h3 t _x20
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h25 : ¬ p false 3 4 := fun t => c138 h h24 h1 t h3 h0 h2
  have h26 : ¬ p false 1 4 := fun t => c82 h h24 h20 h21 h3 t h10
  exact c1218 h _x1 h26 _x10 h23 h11 h25 h13 h7
theorem c16612 (_x16 : p false 3 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 4 5 := fun t => c531 h _x27 _x22 _x31 t _x37 _x39
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c108 h h2 t h3 h0 _x14 h5
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c527 h _x27 _x22 _x31 _x38 _x37 t
  have h9 : ¬ p false 0 5 := fun t => c138 h t h2 _x16 h3 h0 _x14
  have h10 : ¬ p false 5 6 := fun t => c776 h h3 h0 _x14 t _x20 _x16
  have h11 : ¬ p false 1 6 := fun t => c806 h t h3 _x16 h5 _x14 h1
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : ¬ p true 1 4 := fun t => c613 h _x27 h12 _x31 t _x37 _x39
  have h16 : ¬ p true 1 2 := fun t => c14517 h h12 _x31 _x14 _x20 _x27 _x25 h7 h15 _x37 _x29 t
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c16600 h t _x36 h15 h16 h4 h8 h14 _x39 h12 _x27 _x31 _x25 _x22)
  have h18 : ¬ p true 2 3 := fun t => c297 h h17 _x22 _x31 h13 _x39 t
  have h19 : ¬ p true 2 5 := fun t => c305 h h17 _x22 h14 _x39 _x38 t
  exact c1489 h h16 h18 h19 _x36 _x25 h15 h4 h8
theorem c16613 (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 3 5 := fun t => c16591 h t _x29 h3 _x25 _x1
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16608 h t _x20 _x27 _x29 _x10 _x25 _x1)
  have h7 : ¬ p false 3 6 := fun t => c16610 h t _x20 _x27 _x29 _x10 _x25 _x1
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c16611 h t _x20 _x27 _x29 _x10 _x25 _x1
  have h10 : ¬ p false 3 4 := fun t => c16612 h t h9 h8 h6 _x20 _x27 h5 _x29 h3 h2 _x25 h1
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p true 4 5 := fun t => c531 h _x27 h1 h3 t h6 h8
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c108 h h11 t h12 h0 h2 h14
  have h16 : ¬ p true 4 6 := fun t => c527 h _x27 h1 h3 h5 h6 t
  have h17 : ¬ p true 2 3 := fun t => c287 h _x27 h1 h3 _x35 t h8
  have h18 : ¬ p true 1 2 := fun t => c267 h _x27 h1 t _x35 h5 h8
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c1504 h _x23 h18 h17 h9 _x25 t h13 h16)
  have h21 : ¬ p false 1 6 := fun t => c204 h h11 _x2 h19 h12 t _x20
  have h22 : ¬ p true 0 5 := fun t => c613 h _x27 t h3 h20 h6 h8
  have h23 : ¬ p true 5 6 := fun t => c515 h _x27 h1 h20 h6 h5 t
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c1218 h _x1 t _x10 h21 h15 h10 h4 h7)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  exact c432 h h25 _x2 h0 h24 _x20 h26
theorem c16614 (_x23 : ¬ p true 0 2) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 3 5 := fun t => c16591 h t _x29 h3 _x25 _x1
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16608 h t _x20 _x27 _x29 _x10 _x25 _x1)
  have h7 : ¬ p false 3 6 := fun t => c16610 h t _x20 _x27 _x29 _x10 _x25 _x1
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c16611 h t _x20 _x27 _x29 _x10 _x25 _x1
  have h10 : ¬ p false 3 4 := fun t => c16612 h t h9 h8 h6 _x20 _x27 h5 _x29 h3 h2 _x25 h1
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p true 4 5 := fun t => c531 h _x27 h1 h3 t h6 h8
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c108 h h12 t h13 h0 h2 h15
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c527 h _x27 h1 h3 h5 h6 t
  have h19 : ¬ p true 2 5 := fun t => c16613 h t _x23 _x2 _x20 _x27 _x29 _x10 _x25 _x1
  have h20 : ¬ p true 0 5 := fun t => c9455 h _x23 h9 t _x27 h8 h19 _x25 h3 h14 h18
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c486 h h21 h12 _x20 t h0 h2
  have h23 : ¬ p false 5 6 := fun t => c6597 h h12 h22 h4 h2 h11 h10 t h7 _x20 h15 h21 h16 _x2
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h25 : ¬ p true 1 4 := fun t => c563 h _x27 h17 h6 t h3 h24
  have h26 : ¬ p true 1 2 := fun t => c14516 h h24 h19 h9 h3 h2 _x20 _x27 _x25 h17 h25 h6 h13 t
  exact c1499 h _x23 h26 h19 h9 _x25 h25 h14 h18
theorem c16615 (_x35 : p true 2 5) (_x23 : p true 0 2) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 6 := fun t => c305 h _x23 _x22 t _x39 _x38 _x35
  have h1 : ¬ p true 2 3 := fun t => c287 h _x27 _x22 _x31 _x35 t _x39
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  exact c204 h _x4 _x2 h3 _x8 h2 _x20
theorem c16616 (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c531 h _x27 _x22 _x31 t _x37 _x39
  have h1 : ¬ p true 1 4 := fun t => c563 h _x27 _x24 _x37 t _x31 _x42
  have h2 : ¬ p true 2 3 := fun t => c297 h _x23 _x22 _x31 _x42 _x39 t
  exact c1489 h _x28 h2 _x35 _x36 _x25 h1 h0 _x41
theorem c16617 (_x2 : p false 0 2) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 3 5 := fun t => c16591 h t _x29 h3 _x25 _x1
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16608 h t _x20 _x27 _x29 _x10 _x25 _x1)
  have h7 : ¬ p false 3 6 := fun t => c16610 h t _x20 _x27 _x29 _x10 _x25 _x1
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c16611 h t _x20 _x27 _x29 _x10 _x25 _x1
  have h10 : ¬ p false 3 4 := fun t => c16612 h t h9 h8 h6 _x20 _x27 h5 _x29 h3 h2 _x25 h1
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p true 4 5 := fun t => c531 h _x27 h1 h3 t h6 h8
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c108 h h11 t h12 h0 h2 h14
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c527 h _x27 h1 h3 h5 h6 t
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c16614 h t _x2 _x20 _x27 _x29 _x10 _x25 _x1)
  have h19 : ¬ p true 1 2 := fun t => c315 h _x27 h18 t h3 h5 h8
  have h20 : ¬ p true 2 5 := fun t => c16615 h t h18 _x2 h8 _x20 _x27 h5 h12 h3 h11 h1
  have h21 : ¬ p true 5 6 := fun t => c16616 h t h20 h19 h18 h9 h16 h8 h17 h6 _x27 h3 _x25 h1
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 1 6 := fun t => c440 h h11 _x2 h0 t h22 h14
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c1218 h _x1 t _x10 h23 h15 h10 h4 h7)
  have h26 : ¬ p true 2 3 := fun t => c327 h _x27 h18 t h5 h3 h24
  have h27 : ¬ p false 2 3 := fun t => c796 h h25 h12 t h2 h22 _x20
  exact c12 h h27 h26
theorem c16618 (_x35 : p true 2 5) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 6 := fun t => c305 h _x23 _x22 t _x39 _x38 _x35
  have h1 : ¬ p true 2 3 := fun t => c287 h _x27 _x22 _x31 _x35 t _x39
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  exact c794 h h2 _x8 h3 _x14 _x19 _x20
theorem c16619 (_x12 : p false 2 3) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c794 h t _x8 _x12 _x14 _x19 _x20
  have h1 : ¬ p false 1 4 := fun t => c796 h t _x8 _x12 _x14 _x21 _x20
  exact c1218 h _x1 h1 _x10 h0 _x3 _x16 _x17 _x18
theorem c16620 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 3 5 := fun t => c16591 h t _x29 h1 _x25 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16608 h t _x20 _x27 _x29 _x10 _x25 _x1)
  have h9 : ¬ p true 4 6 := fun t => c527 h _x27 h7 h1 h3 h8 t
  have h10 : ¬ p false 3 6 := fun t => c16610 h t _x20 _x27 _x29 _x10 _x25 _x1
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c531 h _x27 h7 h1 t h8 h11
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c108 h h6 t h4 h0 h5 h13
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c16611 h t _x20 _x27 _x29 _x10 _x25 _x1
  have h17 : ¬ p false 3 4 := fun t => c16612 h t h16 h11 h8 _x20 _x27 h3 _x29 h1 h5 _x25 h7
  have h18 : ¬ p false 0 2 := fun t => c16617 h t _x20 _x27 _x29 _x10 _x25 _x1
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c315 h _x27 h19 t h1 h3 h11
  have h21 : ¬ p true 2 5 := fun t => c16618 h t h19 h13 h11 _x20 _x27 h3 h4 h1 h5 h7
  have h22 : ¬ p true 5 6 := fun t => c16616 h t h21 h20 h19 h16 h15 h11 h9 h8 _x27 h1 _x25 h7
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c16619 h t h23 h17 h14 h13 h10 _x20 h2 h4 _x10 h5 _x1
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 1 6 := fun t => c327 h _x27 h19 h25 h3 h1 t
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h26)
  have h28 : ¬ p false 0 5 := fun t => c486 h t h6 _x20 h27 h0 h5
  have h29 : ¬ p false 0 6 := fun t => c484 h t h6 h13 h5 h0 h27
  exact c972 h _x1 h18 h28 h29 h24 h17 h2 h10
theorem c16621 (_x2 : p false 0 2) (_x39 : p true 3 6) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 h3 h2 t h4
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c138 h t h1 h6 _x8 h0 _x14
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c523 h h8 _x22 t h4 _x39 h2
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c222 h h1 _x2 t _x18 _x8 h10
  have h12 : ¬ p false 1 6 := fun t => c198 h h1 _x2 h0 t _x18 h6
  have h13 : ¬ p false 0 6 := fun t => c194 h t _x2 h0 h10 h6 _x18
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c1875 h h7 _x10 _x17 t h13 h12 h11 _x20)
  have h17 : ¬ p true 1 2 := fun t => c271 h h8 _x22 t h14 _x39 h2
  have h18 : ¬ p false 0 3 := fun t => c108 h h1 t _x8 h0 _x14 h16
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 4 5 := fun t => c545 h h19 _x22 h15 h4 t h2
  exact c16605 h h14 h17 h20 h9 h15 h19 _x39 h5 _x27 h2 h3 _x25 _x22
theorem c16622 (_x39 : p true 3 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p false 3 5 := fun t => c16591 h t _x29 h4 _x25 _x1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 4 6 := fun t => c16620 h t _x27 _x29 _x10 _x25 _x1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c527 h _x27 h7 h4 h6 t h9
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c138 h t h3 h11 h1 h0 h2
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c523 h h13 h7 t h9 _x39 h6
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c774 h h15 h0 h2 t _x18 h11
  have h17 : ¬ p false 0 2 := fun t => c16621 h t _x39 _x18 h8 _x27 h5 h1 _x10 h2 _x25 h7
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c293 h h18 h7 h4 h6 _x39 t
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 0 3 := fun t => c248 h h3 t _x18 h20 h0 h15
  have h22 : ¬ p false 0 6 := fun t => c258 h t h3 h11 h1 h0 h20
  have h23 : ¬ p false 4 5 := fun t => c820 h h15 h1 _x18 h20 h2 t
  exact c1078 h _x1 h17 h21 h22 _x10 h5 h23 h16
theorem c16623 (_x3 : p false 0 3) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 h2 h1 t _x41
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p false 1 6 := fun t => c198 h _x4 h5 h0 t _x18 h4
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 0 5 := fun t => c138 h t _x4 h4 h8 h0 _x14
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 h8 h0 _x14 t
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c545 h t _x22 h7 _x41 h12 h1
  have h14 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 h2 h12 t _x36
  have h15 : ¬ p true 1 2 := fun t => c391 h h10 _x22 t _x36 _x41 h12
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c1460 h _x23 h15 h14 t h13 _x29 h3 _x39)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c2337 h t h6 h5 h0 h11 _x17 _x4 _x10 h9 h16 _x3 h8)
  exact c16406 h _x3 _x18 h1 _x41 _x27 h2 _x29 h18 h17 _x4 _x22
theorem c16624 (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 h3 h2 t _x41
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : ¬ p false 5 6 := fun t => c654 h h1 h6 _x14 t _x18 h5
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p false 1 6 := fun t => c198 h h1 h6 h0 t _x18 h5
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c291 h _x27 _x22 h3 h2 t _x36
  have h12 : ¬ p false 0 3 := fun t => c16623 h t _x36 _x23 _x39 _x18 _x41 _x27 _x17 _x29 _x10 _x14 h1 _x22
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c545 h h13 _x22 h10 _x41 t h2
  have h15 : ¬ p true 1 4 := fun t => c525 h h13 _x22 t _x41 h8 h2
  have h16 : ¬ p true 2 5 := fun t => c301 h h13 _x22 h10 _x36 t h2
  exact c6567 h h11 _x25 h15 h16 h14 h3 h4 h13 _x23 h2 _x27
theorem c16625 (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 h4 h3 t _x41
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c138 h t h2 h6 h1 h0 _x14
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : ¬ p false 1 6 := fun t => c198 h h2 h9 h0 t _x18 h6
  have h11 : ¬ p false 5 6 := fun t => c654 h h2 h9 _x14 t _x18 h6
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : ¬ p true 2 6 := fun t => c16624 h t _x23 _x39 _x18 _x41 _x27 _x17 _x29 _x10 _x14 _x25 _x22
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c222 h h2 h9 h15 _x18 h1 t
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c571 h _x27 t h3 h4 h17 _x41
  have h19 : ¬ p true 4 5 := fun t => c16561 h h12 h13 _x22 h4 h17 h5 h8 h14 t _x41 _x27 _x29
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  exact c108 h h2 h20 h1 h0 _x14 h21
theorem c16626 (_x36 : p true 2 6) (_x23 : p true 0 2) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 _x31 _x38 t _x41
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 0 5 := fun t => c138 h t _x4 h2 _x8 h0 _x14
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 2 3 := fun t => c291 h _x27 _x22 _x31 _x38 t _x36
  have h6 : ¬ p true 1 4 := fun t => c463 h h4 _x23 _x36 _x41 t _x31
  have h7 : ¬ p true 4 5 := fun t => c413 h _x23 _x22 _x31 t _x41 _x36
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h11 : ¬ p false 1 6 := fun t => c842 h t h9 h10 _x14 h8 _x18
  have h12 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 _x14 h10
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  exact c341 h h14 _x23 _x36 h13 _x31 _x38
theorem c16627 (_x3 : p false 0 3) (_x23 : p true 0 2) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 3 5 := fun t => c16591 h t _x29 _x31 _x25 _x1
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p true 3 4 := fun t => c527 h _x27 h5 _x31 h4 t h6
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h10 : ¬ p true 2 6 := fun t => c16626 h t _x23 _x18 h6 _x27 h4 h2 _x31 h9 h1 h5
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c258 h t h1 h8 h2 h0 h11
  have h13 : ¬ p false 0 5 := fun t => c138 h t h1 h8 h2 h0 h9
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p false 4 5 := fun t => c108 h h1 _x3 h2 h0 h9 t
  have h16 : ¬ p false 1 4 := fun t => c248 h h1 _x3 _x18 h11 h0 t
  have h17 : ¬ p true 2 5 := fun t => c16406 h _x3 _x18 h4 h6 _x27 _x31 _x29 h11 t h1 h5
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h20 : ¬ p true 1 2 := fun t => c435 h _x27 _x23 t _x31 h18 h6
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c16560 h t h20 h5 h17 h19 h7 h10 h18 h6 _x27 _x29 _x31)
  have h22 : ¬ p true 5 6 := fun t => c417 h _x23 h5 _x31 t h6 h21
  have h23 : ¬ p true 1 6 := fun t => c449 h h14 _x23 h21 h6 t _x31
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h26 : ¬ p false 0 2 := fun t => c336 h _x3 t h9 h24 h25 h2
  have h27 : ¬ p false 2 4 := fun t => c802 h h25 h2 h8 t h9 h24
  exact c1024 h _x1 h26 h13 h12 h16 h27 h15 _x20
theorem c16628 (_x18 : p false 3 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 3 5 := fun t => c16591 h t _x29 h1 _x25 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 4 6 := fun t => c16620 h t _x27 _x29 _x10 _x25 _x1
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 3 4 := fun t => c527 h _x27 h4 h1 h3 t h6
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p true 3 6 := fun t => c16622 h t _x18 _x27 _x29 _x10 _x25 _x1
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c16625 h t h12 _x18 h6 _x27 h2 _x29 _x10 h10 _x25 h4)
  have h14 : ¬ p true 2 6 := fun t => c16626 h t h13 _x18 h6 _x27 h3 h9 h1 h10 h11 h4
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 0 6 := fun t => c258 h t h11 h8 h9 h0 h15
  have h17 : ¬ p false 0 3 := fun t => c16627 h t h13 _x18 h5 _x27 _x29 h1 _x25 _x1
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c571 h _x27 h18 h3 h1 t h6
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p false 5 6 := fun t => c774 h h20 h0 h10 t _x18 h8
  have h22 : ¬ p false 0 2 := fun t => c222 h h11 t h15 _x18 h9 h20
  have h23 : ¬ p false 4 5 := fun t => c820 h h20 h9 _x18 h15 h10 t
  exact c1078 h _x1 h22 h17 h16 _x10 h2 h23 h21
theorem c16629 (_x3 : p false 0 3) (_x36 : p true 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 h2 h1 t h3
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c138 h t _x4 h5 _x8 h0 _x14
  have h7 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 h0 _x14 t
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 h2 h8 t _x36
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c13322 h _x10 h6 _x18 h7 _x20 _x3 t _x4 h10 _x17)
  have h12 : ¬ p false 1 6 := fun t => c244 h h11 _x3 h5 h10 h0 t
  have h13 : ¬ p false 2 6 := fun t => c258 h h11 _x4 h5 _x8 h0 t
  exact c1872 h h6 _x10 _x17 h7 h12 h13 _x18 _x20
theorem c16630 (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 h3 h2 t h4
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c138 h t h1 h6 _x8 h0 _x14
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h10 : ¬ p true 1 4 := fun t => c523 h h8 _x22 t h4 h9 h2
  have h11 : ¬ p true 2 3 := fun t => c291 h _x27 _x22 h3 h2 t _x36
  have h12 : ¬ p false 0 3 := fun t => c16629 h t _x36 _x18 _x20 _x27 _x17 _x8 _x10 _x14 h1 _x22
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c533 h h13 _x22 h3 t h4 h9
  have h15 : ¬ p true 2 5 := fun t => c289 h h13 _x22 h3 t _x36 h9
  exact c6567 h h11 _x25 h10 h15 h14 h3 h5 h13 _x23 h2 _x27
theorem c16631 (_x23 : ¬ p true 0 2) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 h3 h2 t h4
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c138 h t h1 h6 _x8 h0 _x14
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h10 : ¬ p true 1 4 := fun t => c523 h h8 _x22 t h4 h9 h2
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h12 : ¬ p true 2 6 := fun t => c16630 h t _x23 _x18 _x20 _x27 _x17 _x8 _x10 _x14 _x25 _x22
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c258 h t h1 h6 _x8 h0 h13
  have h15 : ¬ p false 1 6 := fun t => c218 h h1 h11 h13 t _x8 h6
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c1874 h h7 _x10 _x17 t h14 h15 _x18 _x20)
  have h18 : ¬ p false 0 3 := fun t => c108 h h1 t _x8 h0 _x14 h17
  have h19 : ¬ p false 5 6 := fun t => c788 h _x8 h0 h13 t h17 h6
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : ¬ p true 4 5 := fun t => c533 h h20 _x22 h3 t h4 h9
  have h23 : ¬ p true 1 2 := fun t => c13509 h h21 _x25 h8 h20 h17 h11 h3 _x22 h16 h13 _x27 h5 _x8 t
  exact c16606 h _x23 h12 h23 h22 h10 h16 h20 h5 _x27 h3 _x25
theorem c16632 (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 h0 _x14 t
  exact c13322 h _x10 _x5 _x18 h1 _x20 _x3 _x6 _x4 _x13 _x17
theorem c16633 (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 3 5 := fun t => c16591 h t _x29 h1 _x25 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 4 6 := fun t => c16620 h t _x27 _x29 _x10 _x25 _x1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c527 h _x27 h7 h1 h3 t h9
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c138 h t h6 h11 h4 h0 h5
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p false 3 6 := fun t => c16628 h t _x27 _x29 _x10 _x25 _x1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c523 h h13 h7 t h9 h15 h3
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c16631 h t h14 h8 _x27 h2 h4 _x10 h5 _x25 h7)
  have h18 : ¬ p true 2 6 := fun t => c293 h h17 h7 h1 h3 h15 t
  have h19 : ¬ p true 1 2 := fun t => c315 h _x27 h17 t h1 h3 h15
  have h20 : ¬ p true 2 4 := fun t => c643 h h13 h17 t h9 h15 h3
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h23 : ¬ p false 0 6 := fun t => c258 h t h6 h11 h4 h0 h21
  have h24 : ¬ p false 0 3 := fun t => c16632 h t h23 h22 h14 h12 h8 h2 h4 _x10 h5 h6
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h24 t)
  have h26 : ¬ p true 4 5 := fun t => c533 h h25 h7 h1 t h9 h15
  have h27 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h26)
  have h28 : ¬ p false 5 6 := fun t => c788 h h4 h0 h21 t h27 h11
  have h29 : ¬ p false 1 6 := fun t => c806 h t h4 h11 h27 h5 h21
  have h30 : p true 5 6 := Classical.byContradiction (fun t => c21 h h28 t)
  have h31 : p true 1 6 := Classical.byContradiction (fun t => c11 h h29 t)
  have h32 : ¬ p true 2 3 := fun t => c297 h h17 h7 h1 h30 h15 t
  have h33 : ¬ p true 2 5 := fun t => c305 h h17 h7 h31 h15 h3 t
  exact c5023 h h10 _x25 h16 h18 h3 h7 h32 h31 h19 h25 h33
theorem c16634 (_x18 : p false 3 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 _x8 _x18 _x20
  have h4 : ¬ p false 4 5 := fun t => c772 h _x8 h0 _x14 t _x20 _x18
  have h5 : ¬ p false 0 5 := fun t => c374 h _x6 t _x14 h0 _x8 _x18
  have h6 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t h0 _x8 _x18
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h10 : ¬ p true 3 4 := fun t => c65 h h7 _x22 h2 h1 t h9
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c776 h _x8 h0 _x14 t _x20 h11
  have h13 : ¬ p false 2 6 := fun t => c258 h _x6 _x4 h11 _x8 h0 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c1520 h h3 t h6 h13 h5 _x10 _x17 h12)
  have h16 : ¬ p true 1 6 := fun t => c429 h h7 _x22 t h14 h8 h9
  have h17 : ¬ p false 1 6 := fun t => c260 h _x6 _x4 h11 h15 h0 t
  exact c11 h h17 h16
theorem c16635 (_x3 : p false 0 3) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 3 4 := fun t => c190 h h1 h3 h0 h2 t _x20
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 4 5 := fun t => c108 h h6 _x3 h2 h0 _x14 t
  have h8 : ¬ p false 2 4 := fun t => c226 h h1 _x3 h2 h0 t _x20
  have h9 : ¬ p false 5 6 := fun t => c346 h h1 _x3 h2 h0 _x14 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h13 : ¬ p true 1 2 := fun t => c779 h _x31 t _x36 _x39 h5 h10
  have h14 : ¬ p true 1 6 := fun t => c857 h t _x31 _x38 h5 h11 _x36
  have h15 : ¬ p true 1 4 := fun t => c833 h _x31 t h11 _x36 _x39 _x38
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c905 h _x23 t _x25 _x27 h13 _x29 h15 h14)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c895 h _x23 _x25 t _x27 h13 _x29 h15 h14)
  exact c685 h h17 h16 h5 h11 _x36 h12
theorem c16636 (_x32 : p true 1 6) (_x40 : p true 4 5) (_x3 : ¬ p false 0 3) (_x36 : p true 2 6) (_x2 : p false 0 2) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 3 4 := fun t => c190 h _x6 _x2 h0 _x8 t _x20
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 2 4 := fun t => c857 h _x32 h6 h5 h3 t _x36
  have h9 : ¬ p true 0 5 := fun t => c539 h t h7 _x32 h4 h3 _x40
  have h10 : ¬ p true 5 6 := fun t => c549 h h1 h7 _x32 t _x40 h3
  have h11 : ¬ p true 2 3 := fun t => c861 h _x32 h6 _x40 h3 t _x36
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h16 : ¬ p false 1 6 := fun t => c256 h _x6 _x4 h12 h15 _x8 t
  have h17 : ¬ p false 1 4 := fun t => c432 h h13 _x2 h0 t _x20 h14
  exact c1218 h _x1 h17 _x10 h16 _x3 h2 _x17 _x18
theorem c16637 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 3 5 := fun t => c16591 h t _x29 h2 _x25 _x1
  have h7 : ¬ p true 0 6 := fun t => c16633 h t _x29 _x10 _x25 _x1
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c16634 h t _x20 h8 h6 h5 _x10 h4 h3 h1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h12 : ¬ p false 0 3 := fun t => c16635 h t _x36 _x23 h10 _x20 h7 h11 _x29 h2 h4 _x25
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c289 h h13 h1 h2 t _x36 h10
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h16 : ¬ p false 3 4 := fun t => c190 h h8 h15 h0 h5 t _x20
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c779 h h2 t _x36 h10 h17 _x40
  have h19 : ¬ p true 4 6 := fun t => c533 h h13 h1 h2 _x40 t h10
  have h20 : ¬ p true 1 6 := fun t => c16636 h t _x40 h12 _x36 h15 h9 _x20 h8 h6 h5 _x10 h3 _x1
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 0 5 := fun t => c486 h t h3 _x20 h21 h0 h4
  have h23 : ¬ p false 2 3 := fun t => c204 h h3 h15 t h5 h21 _x20
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h26 : ¬ p true 2 4 := fun t => c699 h h24 h13 h10 _x36 t _x40
  have h27 : ¬ p true 5 6 := fun t => c295 h h13 h1 h2 t _x36 h25
  exact c1599 h _x23 h18 h26 h14 h7 h20 h19 h27
theorem c16638 (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c16633 h t _x29 _x10 _x25 _x1
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 3 4 := fun t => c190 h h2 h4 h0 h3 t _x20
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p false 3 5 := fun t => c16591 h t _x29 h9 _x25 _x1
  have h11 : ¬ p false 3 6 := fun t => c16634 h t _x20 h2 h10 h3 _x10 h8 h7 h6
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h14 : ¬ p false 0 3 := fun t => c16635 h t _x36 _x23 h12 _x20 h1 h13 _x29 h9 h8 _x25
  have h15 : ¬ p true 4 5 := fun t => c16637 h t _x36 _x23 _x20 _x29 _x10 _x25 _x1
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c484 h h2 h7 h16 h8 h0 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c1218 h _x1 t _x10 h17 h14 h5 h10 h11)
  have h20 : ¬ p false 0 5 := fun t => c494 h h2 t h8 h0 h19 _x20
  have h21 : ¬ p false 2 3 := fun t => c13311 h h19 h2 h0 h8 _x20 t h4
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  exact c299 h h22 h6 h18 _x36 h23 h13
theorem c16639 (_x32 : p true 1 6) (_x40 : p true 4 5) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 0 5 := fun t => c539 h t h6 _x32 h3 h2 _x40
  have h8 : ¬ p true 5 6 := fun t => c549 h h1 h6 _x32 t _x40 h2
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : ¬ p false 1 6 := fun t => c486 h h9 h5 _x20 t h0 h4
  have h12 : ¬ p false 1 4 := fun t => c468 h h9 h5 t h0 _x15 h10
  exact c1218 h _x1 h12 _x10 h11 _x3 _x16 _x17 _x18
theorem c16640 (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x27 : ¬ p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 5 6 := fun t => c517 h _x26 _x22 _x30 _x37 _x39 t
  have h1 : ¬ p true 2 5 := fun t => c51 h _x26 _x22 _x30 _x37 _x33 t
  exact c1599 h _x23 _x28 _x34 h1 _x27 _x32 _x41 h0
theorem c16641 (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 2 6 := fun t => c16638 h t _x23 _x20 _x29 _x10 _x25 _x1
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c228 h h2 t h1 h0 h4 _x20
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c16633 h t _x29 _x10 _x25 _x1
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : ¬ p false 3 4 := fun t => c190 h h8 h9 h0 h1 t _x20
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h15 : ¬ p false 3 5 := fun t => c16591 h t _x29 h14 _x25 _x1
  have h16 : ¬ p false 3 6 := fun t => c16634 h t _x20 h8 h15 h1 _x10 h13 h2 h12
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c533 h h6 h12 h14 _x40 t h17
  have h19 : ¬ p true 1 6 := fun t => c16639 h t _x40 h5 h4 h10 h16 _x20 h15 _x10 _x25 _x1
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c486 h t h2 _x20 h20 h0 h13
  have h22 : ¬ p false 2 3 := fun t => c204 h h2 h9 t h1 h20 _x20
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : ¬ p true 2 4 := fun t => c67 h h6 h12 h14 _x40 t h24
  have h26 : ¬ p true 1 2 := fun t => c23 h h23 h12 t h24 h11 _x40
  have h27 : ¬ p true 1 4 := fun t => c16640 h t h26 h25 h24 h23 h19 h18 h11 _x23 h17 h7 h12
  have h28 : ¬ p false 4 5 := fun t => c484 h h8 h2 t h13 h0 h20
  have h29 : p false 5 6 := Classical.byContradiction (fun t => c1669 h h5 h22 h10 h16 h21 _x10 h28 t)
  have h30 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h27)
  exact c466 h h8 h2 h30 h0 h13 h29
theorem c16642 (_x23 : ¬ p true 0 2) (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p false 3 5 := fun t => c16591 h t _x29 h5 _x25 _x1
  have h7 : ¬ p true 0 6 := fun t => c16633 h t _x29 _x10 _x25 _x1
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c16634 h t _x20 h8 h6 h4 _x10 h3 h2 h1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h13 : ¬ p false 3 4 := fun t => c190 h h8 h12 h0 h4 t _x20
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c16638 h t _x23 _x20 _x29 _x10 _x25 _x1
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c228 h h2 t h4 h0 h16 _x20
  have h18 : ¬ p true 4 5 := fun t => c16641 h t _x23 _x20 _x29 _x10 _x25 _x1
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c484 h h8 h2 h19 h3 h0 t
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c1218 h _x1 t _x10 h20 h17 h13 h6 h9)
  have h23 : ¬ p true 2 5 := fun t => c16411 h h20 h6 h17 h8 _x10 h4 h16 t h2 _x1
  have h24 : ¬ p false 0 5 := fun t => c494 h h8 t h3 h0 h22 _x20
  have h25 : ¬ p false 5 6 := fun t => c430 h h8 h12 h0 h22 h19 t
  have h26 : ¬ p false 2 3 := fun t => c13311 h h22 h8 h0 h3 _x20 t h12
  have h27 : p true 0 5 := Classical.byContradiction (fun t => c5 h h24 t)
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c21 h h25 t)
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c12 h h26 t)
  have h30 : ¬ p true 4 6 := fun t => c543 h h27 h1 h21 t h14 h11
  have h31 : ¬ p true 1 4 := fun t => c517 h h27 h1 t h14 h10 h28
  have h32 : ¬ p true 1 2 := fun t => c265 h h27 h1 t h29 h10 h28
  exact c1499 h _x23 h32 h23 h15 _x25 h31 h18 h30
theorem c16643 (_x40 : p true 4 5) (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c16642 h t _x20 _x29 _x10 _x25 _x1)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 3 5 := fun t => c16591 h t _x29 h2 _x25 _x1
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 0 6 := fun t => c16633 h t _x29 _x10 _x25 _x1
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h11 : ¬ p false 3 6 := fun t => c16634 h t _x20 h9 h3 h7 _x10 h10 h6 h5
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c293 h h1 h5 h2 h4 h12 t
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c258 h h9 h6 t h7 h0 h14
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c65 h h1 h5 h2 h4 h16 t
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c228 h h6 t h7 h0 h14 _x20
  have h20 : ¬ p true 2 3 := fun t => c69 h h1 h5 h2 _x40 h16 t
  have h21 : ¬ p true 1 6 := fun t => c16639 h t _x40 h19 h14 h15 h11 _x20 h3 _x10 _x25 _x1
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  exact c256 h h9 h6 h18 h22 h7 h23
theorem c16644 (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c16633 h t _x29 _x10 _x25 _x1
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 3 5 := fun t => c16591 h t _x29 h3 _x25 _x1
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 3 6 := fun t => c16634 h t _x20 h2 h4 h6 _x10 h7 h8 h9
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c16642 h t _x20 _x29 _x10 _x25 _x1)
  have h13 : ¬ p true 2 6 := fun t => c293 h h12 h9 h3 h5 h11 t
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c228 h h8 t h6 h0 h14 _x20
  have h16 : ¬ p false 3 4 := fun t => c258 h h2 h8 t h6 h0 h14
  have h17 : ¬ p true 4 5 := fun t => c16643 h t _x20 _x29 _x10 _x25 _x1
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c484 h h2 h8 h18 h7 h0 t
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c1218 h _x1 t _x10 h19 h15 h16 h4 h10)
  have h22 : ¬ p false 0 5 := fun t => c494 h h2 t h7 h0 h21 _x20
  have h23 : ¬ p false 2 3 := fun t => c252 h h2 h8 h21 h6 t h14
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  exact c329 h h24 h12 h25 h11 h20 h3
theorem c16646 (_x16 : p false 3 4) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x26 : p true 0 5) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t h0 _x8 _x18
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : ¬ p false 2 6 := fun t => c258 h _x6 _x4 _x16 _x8 h0 t
  have h4 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 h0 t _x18 _x16
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  exact c419 h _x26 _x22 h6 h5 h2 _x40
theorem c16647 (_x3 : p false 0 3) (_x23 : ¬ p true 0 2) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x27 : ¬ p true 0 6) (_x17 : ¬ p false 3 5) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 2 4 := fun t => c254 h h3 h2 t h0 h4 _x18
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c374 h h3 t _x14 h0 h4 _x18
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p false 4 5 := fun t => c108 h h2 _x3 h4 h0 _x14 t
  have h13 : ¬ p false 5 6 := fun t => c346 h h3 _x3 h4 h0 _x14 t
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : ¬ p true 1 2 := fun t => c385 h h8 _x22 t h6 h9 h15
  have h17 : ¬ p false 3 4 := fun t => c16646 h t h14 h1 h8 _x18 h3 h4 h2 _x22
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c1764 h t h5 h17 _x20 h7 _x10 _x17 h13)
  have h20 : ¬ p true 0 3 := fun t => c537 h t _x22 h11 h15 h9 h18
  have h21 : ¬ p true 1 6 := fun t => c543 h h8 _x22 t h9 h18 h10
  have h22 : ¬ p false 2 3 := fun t => c250 h h3 h2 h19 h0 t _x18
  have h23 : ¬ p false 2 6 := fun t => c222 h h2 h1 t _x18 h4 h19
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c905 h _x23 h20 _x25 _x27 h16 _x29 t h21)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  exact c837 h h11 h24 h18 h25 h26 h15
theorem c16648 (_x40 : p true 4 5) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x26 : p true 0 5) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 4 := fun t => c254 h h2 _x4 t h0 _x8 _x18
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c16646 h t _x40 h1 _x26 _x18 h2 _x8 _x4 _x22
  have h6 : ¬ p true 3 6 := fun t => c533 h _x24 _x22 _x31 _x40 _x41 t
  have h7 : ¬ p true 1 2 := fun t => c29 h _x24 _x22 t h4 _x40 _x38
  have h8 : ¬ p true 1 6 := fun t => c545 h _x24 _x22 t _x41 _x40 _x38
  have h9 : ¬ p true 2 3 := fun t => c67 h _x24 _x22 _x31 _x40 h4 t
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h11 : ¬ p true 5 6 := fun t => c537 h _x24 _x22 _x31 t _x41 h10
  have h12 : ¬ p true 2 5 := fun t => c61 h _x24 _x22 _x31 t h4 h10
  exact c1605 h _x23 h7 h9 h12 _x27 h8 h6 h11
theorem c16649 (_x23 : ¬ p true 0 2) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x27 : ¬ p true 0 6) (_x17 : ¬ p false 3 5) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 5 := fun t => c374 h h1 t _x14 h0 h2 _x18
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : ¬ p false 0 3 := fun t => c16647 h t _x23 _x18 _x20 _x27 _x17 _x29 _x10 _x14 _x25 _x22
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c16648 h t h11 _x23 h4 _x18 h5 _x27 h6 h2 h7 h8 _x22
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c650 h h1 h9 _x14 h13 t _x18
  have h15 : ¬ p false 1 6 := fun t => c484 h h1 h8 h13 _x14 h0 t
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  exact c543 h h4 _x22 h17 h5 h16 h6
theorem c16650 (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x27 : ¬ p true 0 6) (_x17 : ¬ p false 3 5) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 0 5 := fun t => c374 h h2 t _x14 h0 h4 _x18
  have h8 : ¬ p false 2 4 := fun t => c254 h h2 h6 t h0 h4 _x18
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c16649 h t _x18 _x20 _x27 _x17 _x29 _x10 _x14 _x25 _x22)
  have h12 : ¬ p true 3 4 := fun t => c65 h h11 _x22 h5 h3 t h10
  have h13 : ¬ p true 1 6 := fun t => c449 h h9 h11 h10 h1 t h5
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p false 2 6 := fun t => c258 h h2 h6 h14 h4 h0 t
  have h17 : ¬ p false 0 2 := fun t => c198 h h6 t h0 h15 _x18 h14
  have h18 : ¬ p false 4 5 := fun t => c770 h h15 h0 _x14 t h14 _x18
  have h19 : ¬ p false 2 3 := fun t => c260 h h2 h6 h14 t h0 h15
  exact c1521 h h17 h19 h8 h16 h7 _x10 _x17 h18
theorem c16651 (_x3 : p false 0 3) (_x23 : ¬ p true 0 2) (_x20 : ¬ p false 4 6) (_x27 : ¬ p true 0 6) (_x17 : ¬ p false 3 5) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 3 6 := fun t => c16650 h t _x20 _x27 _x17 _x29 _x10 _x14 _x25 _x22
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 4 5 := fun t => c108 h h9 _x3 h7 h0 _x14 t
  have h11 : ¬ p false 5 6 := fun t => c346 h h5 _x3 h7 h0 _x14 t
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : ¬ p true 0 3 := fun t => c533 h t _x22 h8 h12 h4 h3
  have h15 : ¬ p true 3 4 := fun t => c2332 h t h6 h13 h4 h12 h3
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c138 h t h9 h16 h7 h0 _x14
  have h18 : ¬ p false 2 6 := fun t => c258 h h5 h9 h16 h7 h0 t
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1872 h h17 _x10 _x17 h10 t h18 h2 _x20)
  have h22 : ¬ p true 1 4 := fun t => c523 h h19 _x22 t h4 h3 h6
  have h23 : ¬ p true 1 2 := fun t => c391 h h19 _x22 t h20 h4 h12
  have h24 : ¬ p false 2 4 := fun t => c214 h h5 h1 t h16 h7 h21
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c905 h _x23 h14 _x25 _x27 h23 _x29 h22 t)
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  exact c419 h h19 _x22 h25 h20 h26 h12
theorem c16652 (_x16 : p false 3 4) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 4 5 := fun t => c533 h _x24 _x22 _x31 t _x41 _x39
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c484 h _x6 h1 h3 _x14 h0 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p false 0 5 := fun t => c138 h t h1 _x16 _x8 h0 _x14
  have h7 : ¬ p false 2 6 := fun t => c258 h _x6 h1 _x16 _x8 h0 t
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h10 : ¬ p true 1 2 := fun t => c271 h h8 _x22 t h9 _x39 _x38
  have h11 : ¬ p true 2 5 := fun t => c289 h _x24 _x22 _x31 t h9 _x39
  exact c8354 h _x23 h10 _x39 h5 _x24 h2 h11 _x25 _x31 _x41 h8
theorem c16653 (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 3 5 := fun t => c16591 h t _x29 h3 _x25 _x1
  have h5 : ¬ p true 0 6 := fun t => c16633 h t _x29 _x10 _x25 _x1
  have h6 : ¬ p false 4 6 := fun t => c16644 h t _x29 _x10 _x25 _x1
  have h7 : ¬ p false 3 6 := fun t => c16650 h t h6 h5 h4 _x29 _x10 h2 _x25 h1
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h14 : ¬ p false 0 3 := fun t => c16651 h t _x23 h6 h5 h4 _x29 _x10 h2 _x25 h1
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c533 h h15 h1 h3 t h9 h8
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c484 h h10 h13 h17 h2 h0 t
  have h19 : ¬ p false 3 4 := fun t => c16652 h t h15 _x23 h8 h9 h10 h11 h12 h3 h2 _x25 h1
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c1218 h _x1 t _x10 h18 h14 h19 h4 h7)
  have h22 : ¬ p true 5 6 := fun t => c537 h h15 h1 h3 t h9 h20
  have h23 : ¬ p false 5 6 := fun t => c466 h h10 h13 h21 h0 h2 t
  exact c21 h h23 h22
theorem c16654 (_x3 : p false 0 3) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 h0 _x14 t
  have h2 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 _x8 h0 _x14 t
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  exact c2332 h _x37 _x38 h4 _x41 h3 _x39
theorem c16655 (_x29 : ¬ p true 1 3) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 3 5 := fun t => c16591 h t _x29 h1 _x25 _x1
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 6 := fun t => c16633 h t _x29 _x10 _x25 _x1
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c16644 h t _x29 _x10 _x25 _x1
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p false 3 6 := fun t => c16650 h t h10 h8 h6 _x29 _x10 h2 _x25 h4
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c16653 h t _x29 _x10 _x25 _x1)
  have h15 : ¬ p true 2 6 := fun t => c293 h h14 h4 h1 h7 h13 t
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c258 h h9 h3 t h5 h0 h16
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p false 0 3 := fun t => c16654 h t h18 h13 h11 h9 h7 h5 h2 h3
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p true 4 5 := fun t => c533 h h20 h4 h1 t h11 h13
  have h22 : ¬ p true 5 6 := fun t => c537 h h20 h4 h1 t h11 h18
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : ¬ p false 1 6 := fun t => c484 h h9 h3 h23 h2 h0 t
  have h26 : ¬ p false 1 4 := fun t => c466 h h9 h3 t h0 h2 h24
  exact c1218 h _x1 h26 _x10 h25 h19 h17 h6 h12
theorem c16656 (_x20 : p false 4 6) (_x15 : p false 2 6) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 2 := fun t => c192 h h2 t h0 _x8 _x18 _x20
  have h4 : ¬ p false 4 5 := fun t => c772 h _x8 h0 h1 t _x20 _x18
  have h5 : ¬ p false 1 4 := fun t => c768 h t h0 h1 _x17 _x18 _x20
  have h6 : ¬ p false 0 3 := fun t => c692 h h2 t _x17 h1 _x15 _x20
  exact c1031 h _x1 h3 h6 _x6 h5 _x13 _x16 h4
theorem c16657 (_x3 : p false 0 3) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x29 : p true 1 3) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c138 h h2 _x4 t _x8 h0 _x14
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 h0 _x14 t
  have h6 : ¬ p false 5 6 := fun t => c348 h h2 _x3 _x8 h0 _x15 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  exact c503 h _x27 _x22 _x29 h4 h7 h8
theorem c16658 (_x8 : p false 1 3) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 3 4 := fun t => c138 h h3 h6 t _x8 h0 h5
  have h9 : ¬ p false 0 6 := fun t => c374 h t h3 h5 h0 _x8 _x18
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h9 h1)
  have h13 : ¬ p false 2 4 := fun t => c134 h h3 h6 t h0 _x8 h12
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c159 h h11 h7 h1 h10 h14 t
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c16656 h t h16 h13 h12 h9 h8 _x8 _x18 _x25 _x1
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c155 h h11 h7 h1 t h14 h18
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 1 4 := fun t => c132 h h3 h6 t _x8 h20 h5
  have h22 : ¬ p false 0 3 := fun t => c16657 h t h16 h11 _x8 h1 h5 h6 h7
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c1030 h _x1 t h22 h9 h21 h13 h8 h17)
  have h25 : ¬ p true 5 6 := fun t => c537 h h23 h7 h4 t h18 h10
  have h26 : ¬ p false 5 6 := fun t => c312 h h3 h24 h0 _x8 _x18 t
  exact c21 h h26 h25
theorem c16659 (_x17 : p false 3 5) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : ¬ p false 2 4 := fun t => c702 h h3 _x3 _x18 _x20 t h4
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 2 3 := fun t => c728 h h3 h6 _x20 _x18 t h4
  have h8 : ¬ p false 1 6 := fun t => c486 h h3 h6 _x20 t h0 h4
  have h9 : ¬ p false 1 3 := fun t => c16658 h t _x18 _x10 _x25 _x1
  have h10 : ¬ p false 0 2 := fun t => c648 h h6 t h4 _x17 _x18 _x20
  have h11 : ¬ p false 2 6 := fun t => c692 h h6 _x3 _x17 h4 t _x20
  exact c1175 h _x1 h9 _x10 h8 h10 h7 h5 h11
theorem c16660 (_x3 : p false 0 3) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : ¬ p false 2 4 := fun t => c702 h h3 _x3 _x18 _x20 t h4
  have h6 : ¬ p false 3 5 := fun t => c16659 h t _x3 _x20 _x18 _x10 _x25 _x1
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h6 t h1)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c13058 h t h5 h1 h6)
  exact c494 h h7 h3 h4 h0 h8 _x20
theorem c16661 (_x17 : p false 3 5) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c728 h h3 h1 _x20 _x18 t _x14
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 1 6 := fun t => c486 h h3 h1 _x20 t h0 _x14
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c359 h _x27 _x24 h5 t _x31 h7
  have h9 : ¬ p false 0 2 := fun t => c648 h h1 t _x14 _x17 _x18 _x20
  have h10 : ¬ p false 1 4 := fun t => c768 h t h0 _x14 _x17 _x18 _x20
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : ¬ p true 5 6 := fun t => c323 h _x27 h11 h5 _x29 _x31 t
  have h14 : ¬ p true 3 5 := fun t => c327 h _x27 h11 h5 t _x31 h7
  have h15 : ¬ p true 3 4 := fun t => c207 h _x27 h11 h5 t h12 h7
  have h16 : ¬ p true 2 4 := fun t => c239 h _x27 _x24 h5 t h12 h7
  have h17 : ¬ p true 4 6 := fun t => c203 h _x27 h11 h5 _x29 h12 t
  exact c1793 h _x25 h16 h15 h17 h2 h8 h14 h13
theorem c16662 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 1 6 := fun t => c486 h h3 h6 _x20 t h0 h5
  have h9 : ¬ p false 2 3 := fun t => c728 h h3 h6 _x20 _x18 t h5
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p false 0 3 := fun t => c16660 h t _x20 _x18 _x10 _x25 _x1
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c16661 h t h12 _x20 _x27 _x18 h1 h4 h5 _x25
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h13 t h1)
  have h16 : ¬ p true 2 6 := fun t => c291 h _x27 h7 h4 h14 h10 t
  have h17 : ¬ p false 1 4 := fun t => c494 h h15 h3 h5 h0 t _x20
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  exact c7969 h h11 h9 h8 h6 _x1 h5 h18 _x10 h3 h17 h13
theorem c16663 (_x37 : ¬ p true 3 4) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p false 4 6 := fun t => c16662 h t _x27 _x18 _x10 _x25 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p false 1 3 := fun t => c16658 h t _x18 _x10 _x25 _x1
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : ¬ p false 2 6 := fun t => c720 h h6 h9 h11 _x18 t h8
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1369 h _x1 h3 _x9 _x10 _x6 h12 h1 t)
  have h15 : ¬ p false 0 2 := fun t => c654 h h9 t h8 h14 _x18 h11
  have h16 : ¬ p false 2 4 := fun t => c704 h h9 _x3 _x18 h14 h8 t
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : ¬ p true 3 6 := fun t => c165 h h17 h10 h4 t h2 h18
  have h20 : ¬ p true 2 5 := fun t => c451 h _x27 h17 t h7 h0 h2
  have h21 : ¬ p true 2 3 := fun t => c203 h _x27 h17 t h4 h0 h2
  have h22 : ¬ p true 4 5 := fun t => c413 h h17 h10 h7 t h2 h13
  have h23 : ¬ p true 0 3 := fun t => c225 h t h17 h13 h2 h0 h4
  have h24 : ¬ p true 5 6 := fun t => c417 h h17 h10 h7 t h2 h18
  exact c1693 h h23 h21 _x37 h19 h5 h20 h22 h24
theorem c16664 (_x16 : p false 3 4) (_x37 : p true 3 4) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p false 1 3 := fun t => c16658 h t _x18 _x10 _x25 _x1
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 2 6 := fun t => c720 h h4 h6 _x16 _x18 t h5
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c1369 h _x1 h1 _x9 _x10 _x6 h8 _x20 t)
  have h11 : ¬ p true 0 2 := fun t => c161 h t h7 h2 _x37 h0 h9
  have h12 : ¬ p false 0 2 := fun t => c654 h h6 t h5 h10 _x18 _x16
  exact c2 h h12 h11
theorem c16665 (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16663 h t _x6 _x9 _x3 _x27 _x18 _x10 _x25 _x1)
  have h1 : ¬ p false 4 6 := fun t => c16662 h t _x27 _x18 _x10 _x25 _x1
  have h2 : ¬ p false 1 3 := fun t => c16658 h t _x18 _x10 _x25 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c1369 h _x1 h2 _x9 _x10 _x6 _x15 h1 t)
  have h9 : ¬ p true 2 4 := fun t => c159 h _x27 h6 h3 h0 t h7
  have h10 : ¬ p false 2 4 := fun t => c704 h h5 _x3 _x18 h8 h4 t
  exact c13 h h10 h9
theorem c16666 (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 1 4 := fun t => c128 h h2 _x3 _x17 h1 h0 t
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c366 h h6 _x3 _x18 t h0 h1
  have h8 : ¬ p false 4 6 := fun t => c16662 h t _x27 _x18 _x10 _x25 _x1
  have h9 : ¬ p false 1 3 := fun t => c16658 h t _x18 _x10 _x25 _x1
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16663 h t _x6 h3 _x3 _x27 _x18 _x10 _x25 _x1)
  have h11 : ¬ p false 3 4 := fun t => c16664 h t h10 _x6 h3 h8 _x18 _x10 _x25 _x1
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c16665 h t _x6 h3 _x3 _x27 _x18 _x10 _x25 _x1)
  have h13 : ¬ p false 4 5 := fun t => c700 h h2 _x3 _x18 h12 h1 t
  have h14 : ¬ p false 2 4 := fun t => c712 h h6 h2 t h12 _x18 _x17
  exact c1267 h _x1 h9 _x10 h7 h14 h11 h13 h8
theorem c16667 (_x17 : p false 3 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c366 h h4 _x3 _x18 t h0 h1
  have h6 : ¬ p false 4 6 := fun t => c16662 h t _x27 _x18 _x10 _x25 _x1
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p false 1 3 := fun t => c16658 h t _x18 _x10 _x25 _x1
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c16666 h t _x17 _x3 _x27 _x18 _x10 _x25 _x1)
  have h13 : ¬ p false 2 4 := fun t => c710 h h12 h10 t h1 _x17 _x18
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c155 h _x27 h11 h2 t h14 h7
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 4 5 := fun t => c722 h h12 h10 t h1 h16 _x18
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c1267 h _x1 h8 _x10 h5 h13 t h17 h6)
  have h20 : ¬ p true 2 6 := fun t => c411 h _x27 h11 h9 h18 h14 t
  have h21 : ¬ p false 2 6 := fun t => c720 h h4 h10 h19 _x18 t h1
  exact c15 h h21 h20
theorem c16668 (_x3 : p false 0 3) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16662 h t _x27 _x18 _x10 _x25 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 3 5 := fun t => c16667 h t _x3 _x27 _x18 _x10 _x25 _x1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h9 t h3)
  have h12 : ¬ p true 3 4 := fun t => c527 h _x27 h8 h6 h10 t h2
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c122 h h5 _x3 h13 t h0 h7
  have h15 : ¬ p false 2 4 := fun t => c732 h h11 h5 h7 t h13 _x18
  exact c13058 h h14 h15 h3 h9
theorem c16669 (_x9 : p false 1 4) (_x36 : p true 2 6) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x18 : p false 3 6) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c74 h h2 t h0 _x9 _x16 _x17
  have h4 : ¬ p false 5 6 := fun t => c774 h _x9 h0 _x14 t _x18 _x16
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  exact c345 h _x24 h5 _x36 h6 _x31 _x29
theorem c16670 (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 3 := fun t => c16668 h t _x27 _x18 _x10 _x25 _x1
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p false 4 6 := fun t => c16662 h t _x27 _x18 _x10 _x25 _x1
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p false 1 3 := fun t => c16658 h t _x18 _x10 _x25 _x1
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 2 6 := fun t => c720 h h7 h10 _x16 _x18 t h9
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p false 1 4 := fun t => c16669 h t h12 _x16 _x17 h1 _x18 h5 h8 h9
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c1369 h _x1 h4 h13 _x10 _x6 h11 h2 t)
  have h16 : ¬ p true 0 2 := fun t => c225 h h1 t h12 h3 h14 h5
  have h17 : ¬ p false 0 2 := fun t => c654 h h10 t h9 h15 _x18 _x16
  exact c2 h h17 h16
theorem c16671 (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x8 : ¬ p false 1 3) (_x18 : p false 3 6) (_x29 : p true 1 3) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 0 2 := fun t => c161 h t _x22 _x29 h1 h2 h5
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c318 h h4 h7 h0 t _x18 _x17
  have h9 : ¬ p false 2 3 := fun t => c632 h _x4 h7 t _x18 _x21 _x19
  exact c1736 h _x3 _x8 h9 _x16 _x6 h8 _x15 _x20
theorem c16672 (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16662 h t _x27 _x18 _x10 _x25 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h5 : ¬ p false 0 3 := fun t => c16668 h t _x27 _x18 _x10 _x25 _x1
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c555 h _x27 h6 h4 h3 t h2
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c16658 h t _x18 _x10 _x25 _x1
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p false 3 4 := fun t => c16670 h t _x6 _x17 _x27 _x18 _x10 _x25 _x1
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c537 h h6 h13 h3 t h2 h15
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c16671 h t h17 h14 _x6 _x17 h8 h5 h1 h9 _x18 h4 h12 h13)
  have h19 : ¬ p false 2 4 := fun t => c712 h h11 h12 t h18 _x18 _x17
  have h20 : ¬ p false 0 2 := fun t => c660 h h12 t h18 _x18 _x17 h8
  have h21 : ¬ p false 1 4 := fun t => c780 h t h0 h18 _x18 _x17 h8
  exact c1030 h _x1 h20 h5 _x6 h21 h19 h14 h1
theorem c16673 (_x17 : p false 3 5) (_x27 : p true 0 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 4 6 := fun t => c16662 h t _x27 _x18 _x10 _x25 _x1
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h4 : ¬ p false 0 3 := fun t => c16668 h t _x27 _x18 _x10 _x25 _x1
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c555 h _x27 h5 h3 h2 t h1
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c16672 h t _x17 _x27 _x18 _x10 _x25 _x1)
  have h12 : ¬ p false 2 4 := fun t => c710 h h11 h9 t h8 _x17 _x18
  have h13 : ¬ p false 2 3 := fun t => c722 h h11 h9 h7 h8 t _x18
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  exact c155 h _x27 h10 h3 h15 h14 h1
theorem c16674 (_x27 : p true 0 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 4 6 := fun t => c16662 h t _x27 _x18 _x10 _x25 _x1
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c16668 h t _x27 _x18 _x10 _x25 _x1
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c555 h _x27 h8 h0 h1 t h6
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c16673 h t _x27 _x18 _x10 _x25 _x1
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h11 t h0)
  have h14 : ¬ p true 1 4 := fun t => c571 h _x27 h8 h12 h1 t h6
  have h15 : ¬ p false 2 3 := fun t => c722 h h13 h3 h10 h2 t _x18
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c10616 h _x1 h15 h16 _x18 h11 h2 t h13 h0)
  exact c155 h _x27 h4 h0 h17 h18 h6
theorem c16675 (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 6 := fun t => c720 h h1 h2 h3 _x18 t _x14
  have h5 : ¬ p true 3 5 := fun t => c5742 h _x14 _x32 h2 _x6 h1 _x40 _x18 h3 _x29 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h7 : ¬ p true 3 6 := fun t => c819 h _x31 _x29 t h6 _x34 _x40
  have h8 : ¬ p true 0 2 := fun t => c413 h t _x22 _x31 _x40 _x41 h6
  have h9 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t h6 _x41 _x40
  exact c3072 h h0 _x25 h8 _x37 h9 h7 _x31 h5 h6 _x40 _x34
theorem c16676 (_x16 : p false 3 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x18 : p false 3 6) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 1 6 := fun t => c364 h h3 h1 h2 _x14 h0 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c720 h h8 _x4 _x16 _x18 t _x14
  have h10 : ¬ p true 3 5 := fun t => c5742 h _x14 h5 _x4 h3 h8 h6 _x18 _x16 _x29 t
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : ¬ p true 5 6 := fun t => c11954 h h5 h10 t _x31 h11 _x22 _x27 _x29
  have h13 : ¬ p true 0 2 := fun t => c161 h t _x22 _x29 _x37 _x41 h11
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  exact c654 h _x4 h15 _x14 h14 _x18 _x16
theorem c16677 (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 1 3 := fun t => c16658 h t _x18 _x10 _x25 _x1
  have h7 : ¬ p true 0 6 := fun t => c16674 h t _x18 _x10 _x25 _x1
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h7 h1)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t h7 h1
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h7 h1)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h7 h1)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h7 h1)
  have h14 : ¬ p false 1 6 := fun t => c364 h h8 h12 h9 h3 h0 t
  have h15 : ¬ p false 4 6 := fun t => c16660 h h12 t _x18 _x10 _x25 _x1
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16675 h t h17 h16 h13 h11 h8 _x18 h1 h2 h3 _x25 h5)
  have h19 : ¬ p false 3 4 := fun t => c16676 h t h18 h17 h7 _x18 h1 h2 h3 h4 h5
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c1267 h _x1 h6 _x10 h14 h10 h19 t h15)
  have h21 : ¬ p false 2 6 := fun t => c700 h h4 h12 _x18 t h3 h20
  have h22 : ¬ p false 2 3 := fun t => c722 h h8 h4 h20 h3 t _x18
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  exact c861 h h16 h2 h11 h18 h24 h23
theorem c16678 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 1 3 := fun t => c138 h h7 h10 _x16 t h0 h9
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c1370 h _x1 h12 _x9 _x10 _x6 _x15 h3 t)
  have h14 : ¬ p false 2 3 := fun t => c676 h h10 _x3 t h9 h13 _x20
  have h15 : ¬ p false 0 2 := fun t => c656 h _x3 t h9 h13 _x20 _x16
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : ¬ p true 3 5 := fun t => c291 h _x27 h11 h8 t h16 h1
  have h19 : ¬ p true 5 6 := fun t => c323 h _x27 h17 h16 h5 h8 t
  have h20 : ¬ p true 2 4 := fun t => c167 h _x27 h11 h2 t h16 h4
  have h21 : ¬ p true 2 5 := fun t => c287 h _x27 h11 h8 t h16 h4
  exact c15636 h _x25 h20 h1 h18 h21 h4 h19 h17 _x27 h16 h11 h5
end A5.SevenCert
