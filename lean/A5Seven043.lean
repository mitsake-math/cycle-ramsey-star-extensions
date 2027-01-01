import A5Seven042
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c9527 (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c832 h t _x9 _x13 _x15 _x18 _x17
  have h1 : ¬ p false 1 3 := fun t => c812 h _x9 t _x17 _x14 _x15 _x20
  exact c864 h _x3 _x4 _x5 _x6 _x7 h1 h0 _x11
theorem c9528 (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c9527 h t _x11 _x4 _x5 _x3 _x18 _x15 _x13 _x17 _x6 _x7 _x14 _x20
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c865 h _x3 _x4 _x5 _x6 _x7 t h0 _x11)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c863 h _x3 _x4 _x5 _x6 _x7 h0 t _x11)
  exact c808 h h2 h1 _x16 _x20 _x15 _x14
theorem c9529 (_x33 : p true 2 3) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9526 h t _x7 _x1 _x40 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 2 4 := fun t => c137 h _x26 h5 t _x33 _x29 h7
  have h12 : ¬ p true 3 4 := fun t => c141 h _x26 h5 t _x33 h3 h7
  have h13 : ¬ p true 2 6 := fun t => c373 h h2 _x26 h7 _x29 _x33 t
  have h14 : ¬ p true 3 6 := fun t => c371 h h2 _x26 h7 h3 _x33 t
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h19 : ¬ p false 0 3 := fun t => c664 h t h4 h17 h10 h8 h1
  have h20 : ¬ p false 0 5 := fun t => c662 h t h4 h17 h10 h16 h1
  have h21 : ¬ p false 0 4 := fun t => c648 h t h4 h6 h1 h18 h10
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h23 : ¬ p true 5 6 := fun t => c355 h h2 h22 _x33 h3 h7 t
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c9528 h t h21 h20 h19 h18 h17 h16 h15 h1 h0 _x7 h6 h10)
  have h26 : ¬ p false 1 5 := fun t => c856 h h25 t h1 h16 h15 h17
  have h27 : ¬ p false 1 4 := fun t => c838 h h25 t h16 h1 h6 h17
  have h28 : ¬ p false 1 3 := fun t => c802 h h25 t h16 h15 h6 h24
  exact c866 h h19 h21 h20 h0 _x7 h28 h27 h26
theorem c9530 (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c5102 h t _x11 _x4 _x20 _x18 _x6 _x3 _x5 _x14 _x7 _x12)
  have h1 : ¬ p false 1 4 := fun t => c820 h t h0 _x18 _x15 _x14 _x19
  have h2 : ¬ p false 1 5 := fun t => c798 h t h0 _x12 _x15 _x20 _x19
  exact c863 h _x3 _x4 _x5 _x6 _x7 h1 h2 _x11
theorem c9531 (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h5 : ¬ p false 0 3 := fun t => c652 h t h0 h4 h1 h3 _x18
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c9529 h t _x7 _x1 _x40 _x26 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c630 h t h0 h8 _x18 h3 h1
  have h10 : ¬ p false 0 6 := fun t => c9526 h t _x7 _x1 _x40 _x26 _x29
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h10 _x29)
  have h12 : ¬ p false 0 4 := fun t => c648 h t h0 h4 h11 _x18 h3
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c5102 h t _x11 h12 h3 _x18 h10 h5 h9 h4 _x7 h8)
  have h18 : ¬ p false 2 6 := fun t => c9530 h t _x11 h9 h5 h12 _x18 h8 h10 _x7 h4 h1 h3
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c349 h _x26 h6 _x29 h13 h19 t
  have h21 : ¬ p true 2 4 := fun t => c481 h _x26 h14 t h19 h16 h15
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h24 : ¬ p false 1 4 := fun t => c796 h t h17 h8 h4 h22 h3
  have h25 : ¬ p false 1 5 := fun t => c792 h t h17 h8 h23 h3 h22
  exact c863 h h5 h12 h9 h10 _x7 h24 h25 _x11
theorem c9532 (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9529 h t _x7 _x1 _x40 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p false 0 6 := fun t => c9526 h t _x7 _x1 _x40 _x26 _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c648 h t h5 h6 h3 _x18 h10
  have h12 : ¬ p false 0 3 := fun t => c652 h t h5 h6 h8 h10 _x18
  have h13 : ¬ p false 0 5 := fun t => c630 h t h5 h1 _x18 h10 h8
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c9531 h t _x18 _x7 _x1 _x40 _x26 _x29)
  have h16 : ¬ p false 1 4 := fun t => c842 h h15 t h8 h6 h1 _x18
  have h17 : ¬ p false 1 3 := fun t => c794 h h15 t h1 h6 h8 h10
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c866 h h12 h11 h13 h2 _x7 h17 h16 t)
  have h19 : ¬ p false 2 4 := fun t => c858 h h15 h18 h8 t h1 _x18
  have h20 : ¬ p false 3 4 := fun t => c850 h h15 h18 h6 h1 t h10
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  exact c125 h _x26 h14 h22 h21 h4 h7
theorem c9533 (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x28 : p true 1 2) (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : ¬ p true 1 4 := fun t => c589 h _x26 _x25 t _x29 _x39 _x42
  have h2 : ¬ p true 0 2 := fun t => c313 h _x26 t _x28 _x29 _x39 _x42
  exact c1492 h h2 _x33 _x35 _x36 h1 _x37 _x40 h0
theorem c9534 (_x9 : p false 1 4) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c846 h t _x9 _x20 _x15 _x12 _x17
  have h1 : ¬ p false 1 3 := fun t => c812 h _x9 t _x17 _x14 _x15 _x20
  exact c864 h _x3 _x4 _x5 _x6 _x7 h1 h0 _x11
theorem c9535 (_x36 : ¬ p true 2 6) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c9532 h t _x7 _x1 _x40 _x26 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : ¬ p true 3 4 := fun t => c601 h _x26 h3 t h1 h4 h2
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c9526 h t _x7 _x1 _x40 _x26 _x29
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 2 5 := fun t => c375 h h8 _x26 t h9 _x29 h1
  have h11 : ¬ p true 2 3 := fun t => c9529 h t _x7 _x1 _x40 _x26 _x29
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h7 _x29)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h17 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h20 : ¬ p false 0 3 := fun t => c664 h t h14 h19 h18 h16 h13
  have h21 : ¬ p false 0 5 := fun t => c662 h t h14 h19 h18 h6 h13
  have h22 : ¬ p true 5 6 := fun t => c9533 h t _x36 h5 h10 h1 h11 h9 h3 _x40 _x26 _x29
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h24 : ¬ p false 0 4 := fun t => c628 h t h14 h12 h13 h23 h18
  have h25 : ¬ p false 1 4 := fun t => c9534 h t h24 h21 h20 h19 _x11 h12 h13 h7 _x7 h15 h18
  have h26 : p false 1 3 := Classical.byContradiction (fun t => c865 h h20 h24 h21 h7 _x7 t h25 _x11)
  have h27 : p false 1 5 := Classical.byContradiction (fun t => c863 h h20 h24 h21 h7 _x7 h25 t _x11)
  exact c798 h h27 h26 h12 h19 h18 h16
theorem c9536 (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h2 : ¬ p false 0 6 := fun t => c9526 h t _x7 _x1 _x40 _x26 _x29
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p false 3 6 := fun t => c9532 h t _x7 _x1 _x40 _x26 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c255 h h3 h1 t h0 _x29 h5
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h16 : ¬ p true 3 4 := fun t => c601 h _x26 h1 t h5 h15 h11
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c9535 h t _x11 _x7 _x1 _x40 _x26 _x29)
  have h19 : ¬ p true 0 3 := fun t => c369 h _x26 t h5 h18 h0 h11
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 2 6 := fun t => c664 h h20 h9 t h14 h12 h8
  have h22 : ¬ p false 5 6 := fun t => c644 h h20 h9 h7 h14 t h8
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h24 : ¬ p false 1 4 := fun t => c8331 h t h2 h8 h21 h22 _x1 h20 h4 h17 h12 h9 h10
  have h25 : ¬ p true 1 4 := fun t => c589 h _x26 h1 t _x29 h5 h23
  exact c9 h h24 h25
theorem c9537 (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x7 : ¬ p false 1 2) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 0 3 := fun t => c664 h t _x2 _x15 _x20 _x19 _x17
  have h2 : ¬ p false 1 4 := fun t => c844 h _x11 t _x19 _x17 _x12 _x15
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h5 : ¬ p true 5 6 := fun t => c585 h _x25 h3 _x39 t _x31 h4
  have h6 : ¬ p true 3 4 := fun t => c613 h h0 _x26 _x31 h4 t _x39
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : ¬ p false 0 4 := fun t => c628 h t _x2 _x12 _x17 h7 _x20
  have h10 : ¬ p false 0 5 := fun t => c624 h t _x2 _x12 h8 _x20 h7
  exact c866 h h1 h9 h10 _x6 _x7 _x8 h2 _x10
theorem c9538 (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 0 6 := fun t => c9526 h t _x7 _x1 _x40 _x26 _x29
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h8 _x29)
  have h11 : ¬ p true 2 3 := fun t => c9529 h t _x7 _x1 _x40 _x26 _x29
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c9532 h t _x7 _x1 _x40 _x26 _x29
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 2 4 := fun t => c255 h h9 h1 t h7 _x29 h14
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c9536 h t _x7 _x1 _x40 _x26 _x29)
  have h18 : ¬ p false 1 3 := fun t => c794 h h17 t h12 h2 h4 h6
  have h19 : ¬ p false 1 5 := fun t => c854 h h17 t h10 h12 h16 h6
  have h20 : ¬ p false 2 6 := fun t => c9537 h t h19 h18 h17 h14 h12 h10 h8 _x7 h0 h1 h3 h4 h6 _x26
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c1380 h _x1 _x7 h18 h19 h8 h20 h13 t)
  have h23 : ¬ p true 0 3 := fun t => c369 h _x26 t h14 h21 h7 h3
  have h24 : ¬ p false 0 3 := fun t => c644 h t h0 h16 h6 h22 h10
  exact c3 h h24 h23
theorem c9539 (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 _x37 _x29 _x32 t
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : ¬ p true 2 4 := fun t => c137 h _x26 _x25 t _x33 _x29 _x31
  have h3 : ¬ p true 2 5 := fun t => c9298 h _x33 _x25 _x2 _x32 _x7 _x6 t _x22 _x31 _x26 _x29
  exact c2765 h _x27 _x25 h1 h0 _x37 _x31 _x23 _x28 h3 h2 _x26
theorem c9540 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c9538 h t _x1 _x40 _x26 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c434 h _x6 h3 h2 t h4 h6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h12 : ¬ p false 3 4 := fun t => c650 h _x6 h3 h9 h4 t _x18
  have h13 : ¬ p false 0 3 := fun t => c652 h t h3 h9 h4 h6 _x18
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : ¬ p true 3 6 := fun t => c601 h _x26 h8 h14 t h1 h11
  have h16 : ¬ p true 0 6 := fun t => c599 h t h8 h14 h0 h11 h1
  have h17 : ¬ p true 5 6 := fun t => c597 h _x26 h8 h14 _x29 h1 t
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c430 h _x6 h3 h2 t h4 h18
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c7932 h t _x29 h19 _x17
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c1221 h _x1 h19 h7 _x11 h13 t h12 _x17)
  have h23 : ¬ p false 0 4 := fun t => c7190 h h4 _x15 _x11 h12 h3 h22 t h18 _x1 h2 _x6 h19 _x17
  have h24 : ¬ p true 0 2 := fun t => c5792 h h22 _x29 h0 t
  have h25 : ¬ p true 2 3 := fun t => c9539 h t h24 h21 h16 h14 h1 _x6 h2 h3 h8 h10 h11 _x26 _x29
  have h26 : ¬ p true 2 4 := fun t => c7232 h _x26 h11 h25 h23 h8 h17 h10 h21 t _x29 h20 h0
  exact c1608 h h24 h21 h25 h26 h16 h15 h5 h17
theorem c9541 (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c9538 h t _x1 _x40 _x26 _x29)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 5 6 := fun t => c430 h _x6 h1 h2 h3 h0 t
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 0 3 := fun t => c686 h _x6 t h8 h0 h6 h7
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h14 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h15 : ¬ p true 0 2 := fun t => c325 h _x26 t _x33 _x29 _x32 h5
  have h16 : ¬ p true 1 2 := fun t => c357 h _x26 h10 _x33 t _x32 h5
  have h17 : ¬ p true 2 5 := fun t => c9298 h _x33 h11 h1 _x32 h2 _x6 t h12 h13 _x26 _x29
  exact c1497 h h15 h16 h17 _x36 _x30 _x37 _x40 h14
theorem c9542 (_x17 : ¬ p false 3 5) (_x36 : ¬ p true 2 6) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 3 6 := fun t => c9540 h t _x17 h0 _x11 _x6 _x1 _x40 _x26 _x29
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c601 h _x26 h2 t h11 h1 h5
  have h13 : ¬ p true 1 4 := fun t => c593 h _x26 h2 t h1 h11 h9
  have h14 : ¬ p true 2 3 := fun t => c9541 h t h13 h12 _x36 h1 _x6 _x1 _x40 _x26 _x29
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p true 0 2 := fun t => c5792 h h15 _x29 h9 t
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c1492 h h16 h14 t _x36 h13 h12 _x40 h7)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c1502 h h16 t h14 _x36 h13 h12 _x40 h7)
  exact c9379 h h11 h18 _x6 h1 h17 h3 h4 h6 h8 _x26
theorem c9543 (_x36 : ¬ p true 2 6) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9542 h t _x36 _x11 _x6 _x1 _x40 _x26 _x29)
  have h9 : ¬ p false 3 4 := fun t => c646 h _x6 h1 h3 h8 t h6
  have h10 : ¬ p false 3 6 := fun t => c9251 h h1 h7 h8 t _x6 _x40 _x26 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  exact c601 h _x26 h2 h11 h12 h0 h4
theorem c9544 (_x37 : p true 3 4) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : ¬ p true 3 6 := fun t => c601 h _x26 _x25 _x37 t _x32 _x31
  have h2 : ¬ p true 0 6 := fun t => c599 h t _x25 _x37 _x38 _x31 _x32
  have h3 : ¬ p true 1 2 := fun t => c9525 h _x37 _x32 _x23 _x38 _x33 t _x25 _x31 _x26 _x29
  exact c5598 h h2 h1 _x26 _x33 h3 _x35 _x25 _x34 h0 _x37 _x29
theorem c9545 (_x38 : p true 3 5) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c9543 h t _x11 _x6 _x1 _x40 _x26 _x29)
  have h4 : ¬ p true 2 4 := fun t => c481 h _x26 h2 t h3 h0 h1
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 0 2 := fun t => c339 h _x26 t h3 h0 _x29 _x38
  have h12 : ¬ p true 2 3 := fun t => c299 h _x26 h7 h0 h3 t _x38
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c674 h _x6 t h13 h6 h8 h10
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c353 h _x26 h15 _x29 h0 h3 t
  have h17 : ¬ p true 3 4 := fun t => c9544 h t h16 h12 h11 _x38 h4 h0 h2 h1 _x26 _x29
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c650 h _x6 h5 h6 h8 h18 t
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c593 h _x26 h2 t h0 h20 _x38
  have h22 : ¬ p true 1 2 := fun t => c369 h _x26 h15 h20 h3 t h1
  exact c1507 h h11 h22 h12 h16 h21 h17 _x40 h9
theorem c9546 (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c9543 h t _x11 _x6 _x1 _x40 _x26 _x29)
  have h9 : ¬ p true 2 4 := fun t => c481 h _x26 h1 t h8 h7 h3
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p true 3 5 := fun t => c9545 h t _x11 _x6 _x1 _x40 _x26 _x29
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c626 h _x6 h0 t h12 h4 h6
  have h14 : ¬ p false 0 3 := fun t => c690 h _x6 t h12 h2 h10 h6
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  exact c361 h _x26 h16 h15 h8 h7 h3
theorem c9547 (_x32 : p true 1 6) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c599 h t _x25 _x37 _x38 _x31 _x32
  exact c9539 h _x33 _x23 _x28 h0 _x37 _x32 _x6 _x7 _x2 _x25 _x22 _x31 _x26 _x29
theorem c9548 (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1597 h _x23 _x28 _x34 _x35 _x32 _x39 _x41 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1601 h _x23 _x28 _x34 _x35 t _x32 _x39 _x41)
  exact c595 h h1 _x25 _x37 _x29 _x31 h0
theorem c9549 (_x18 : p false 3 6) (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c9546 h t _x6 _x1 _x40 _x26 _x29)
  have h7 : ¬ p false 1 4 := fun t => c454 h _x6 h5 h4 h3 t h6
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c89 h h2 t _x33 h1 h0 h8
  have h10 : ¬ p true 2 5 := fun t => c133 h _x26 h2 h8 _x29 _x33 t
  have h11 : ¬ p true 2 4 := fun t => c137 h _x26 h2 t _x33 _x29 h0
  have h12 : ¬ p true 1 2 := fun t => c7932 h t _x29 h7 _x17
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c9538 h t _x1 _x40 _x26 _x29)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c650 h _x6 h5 h4 h3 t _x18
  have h18 : ¬ p false 0 3 := fun t => c652 h t h5 h4 h3 h16 _x18
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : ¬ p true 1 6 := fun t => c9547 h t h19 h9 _x33 h12 h1 _x6 h13 h5 h2 h14 h0 _x26 _x29
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c9548 h t h21 h19 h9 h10 h11 h12 h2 h0 h15 _x29)
  have h23 : ¬ p true 0 6 := fun t => c591 h t h2 h8 h0 h1 h22
  have h24 : ¬ p true 5 6 := fun t => c585 h h2 h20 h22 t h0 h8
  exact c2765 h h23 h2 h15 h24 h19 h0 h9 h12 h10 h11 _x26
theorem c9550 (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c9546 h t _x6 _x1 _x40 _x26 _x29)
  have h4 : ¬ p false 1 4 := fun t => c454 h _x6 h2 h1 h0 t h3
  have h5 : ¬ p true 1 2 := fun t => c7932 h t _x29 h4 _x17
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : ¬ p true 2 4 := fun t => c137 h _x26 h8 t _x33 _x29 h9
  have h12 : ¬ p true 2 5 := fun t => c133 h _x26 h8 h7 _x29 _x33 t
  have h13 : ¬ p true 0 2 := fun t => c89 h h8 t _x33 h6 h9 h7
  have h14 : ¬ p false 3 6 := fun t => c9549 h t _x33 _x17 _x6 _x1 _x40 _x26 _x29
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c593 h _x26 h8 h7 t h15 h6
  have h17 : ¬ p true 0 6 := fun t => c591 h t h8 h7 h9 h6 h15
  have h18 : ¬ p true 5 6 := fun t => c589 h _x26 h8 h7 _x29 h15 t
  exact c1599 h h13 h5 h11 h12 h17 h16 h10 h18
theorem c9551 (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 _x38 t
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : ¬ p true 0 6 := fun t => c599 h t _x25 _x37 _x38 _x31 _x32
  have h4 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 _x37 _x29 _x32 t
  have h5 : ¬ p true 2 4 := fun t => c7232 h _x26 _x31 _x33 _x4 _x25 h4 _x22 _x28 t _x29 _x30 _x38
  exact c1608 h h1 _x28 _x33 h5 h3 _x39 h2 h4
theorem c9552 (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h0 t
  have h3 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : ¬ p true 1 6 := fun t => c9551 h t _x39 _x37 _x33 h3 h0 h4 _x4 _x25 h5 _x31 _x26 _x29
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c6494 h h3 _x33 t h7 _x39 h6 h4 _x24 h5 h2 h0)
  have h9 : ¬ p true 0 6 := fun t => c595 h t _x25 _x37 _x29 _x31 h8
  have h10 : ¬ p true 2 4 := fun t => c7166 h _x26 _x37 h8 _x1 h3 t _x29 _x9 _x17
  exact c1611 h h2 h3 _x33 h10 h9 h7 _x39 h6
theorem c9553 (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 _x38 t
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : ¬ p true 1 6 := fun t => c593 h _x26 _x25 _x30 t _x39 _x38
  have h4 : ¬ p true 0 6 := fun t => c591 h t _x25 _x30 _x31 _x38 _x39
  have h5 : ¬ p true 5 6 := fun t => c589 h _x26 _x25 _x30 _x29 _x39 t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c1609 h h1 _x28 _x33 t h4 h3 h2 h5)
  exact c7232 h _x26 _x31 _x33 _x4 _x25 h5 _x22 _x28 h6 _x29 _x30 _x38
theorem c9554 (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c9546 h t _x6 _x1 _x40 _x26 _x29)
  have h4 : ¬ p false 1 4 := fun t => c454 h _x6 h2 h1 h0 t h3
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c9538 h t _x1 _x40 _x26 _x29)
  have h7 : ¬ p false 0 4 := fun t => c484 h _x6 t h0 h1 h6 h3
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : ¬ p true 1 2 := fun t => c7932 h t _x29 h4 _x17
  have h15 : ¬ p true 2 3 := fun t => c9550 h t _x17 _x6 _x1 _x40 _x26 _x29
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c674 h _x6 t h16 h1 h0 h12
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c9553 h t h15 h14 h13 h5 h7 h8 h9 h10 _x26 _x29
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p true 3 4 := fun t => c9552 h h19 t h18 h15 _x17 h4 h7 h8 _x1 h10 _x26 _x29
  have h22 : ¬ p false 3 4 := fun t => c650 h _x6 h2 h1 h0 t h20
  exact c16 h h22 h21
theorem c9555 (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c9546 h t _x6 _x1 _x40 _x26 _x29)
  have h8 : ¬ p false 1 4 := fun t => c454 h _x6 h0 h2 h4 t h7
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c9554 h t _x6 _x1 _x40 _x26 _x29)
  have h11 : ¬ p false 2 3 := fun t => c626 h _x6 h0 t h10 h4 h6
  have h12 : ¬ p false 3 4 := fun t => c646 h _x6 h0 h2 h10 t h6
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : ¬ p true 2 4 := fun t => c137 h _x26 h1 t h13 _x29 h3
  have h16 : ¬ p true 1 2 := fun t => c141 h _x26 h1 h14 h13 t h3
  have h17 : ¬ p true 2 5 := fun t => c133 h _x26 h1 h9 _x29 h13 t
  have h18 : ¬ p true 0 2 := fun t => c87 h _x26 t h13 h14 h9 h3
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h20 : ¬ p false 3 6 := fun t => c638 h _x6 h0 h19 h4 h10 t
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 5 6 := fun t => c589 h _x26 h1 h9 _x29 h21 t
  have h23 : ¬ p true 0 6 := fun t => c613 h t _x26 h3 h9 h14 h21
  exact c2765 h h23 h1 h5 h22 h14 h3 h18 h16 h17 h15 _x26
theorem c9556 (_x18 : p false 3 6) (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c648 h t _x2 _x14 _x17 _x18 _x20
  have h1 : ¬ p false 1 4 := fun t => c768 h t _x7 _x14 _x17 _x18 _x20
  have h2 : ¬ p false 1 5 := fun t => c762 h t _x7 _x13 _x20 _x18 _x17
  have h3 : ¬ p false 1 6 := fun t => c758 h t _x7 _x13 _x19 _x17 _x18
  have h4 : ¬ p false 0 5 := fun t => c642 h t _x2 _x13 _x20 _x18 _x17
  exact c862 h _x3 h0 h4 _x6 _x8 h1 h2 h3
theorem c9557 (_x11 : ¬ p false 1 6) (_x33 : p true 2 3) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9555 h t _x1 _x40 _x26 _x29
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9538 h t _x1 _x40 _x26 _x29)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h11 : ¬ p true 2 4 := fun t => c137 h _x26 h10 t _x33 _x29 h2
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p true 2 6 := fun t => c373 h h1 _x26 h2 _x29 _x33 t
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c664 h t h7 h14 h4 h5 h9
  have h16 : ¬ p false 1 3 := fun t => c784 h t h8 h14 h4 h5 h9
  have h17 : ¬ p false 3 6 := fun t => c9556 h t h16 h15 h12 h9 h0 h8 h7 h6 h5 h4
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c371 h h1 _x26 h2 t _x33 h18
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h21 : ¬ p true 2 5 := fun t => c287 h h1 h20 h2 t _x33 h18
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h23 : ¬ p true 0 2 := fun t => c329 h _x26 t _x33 h18 h22 h2
  have h24 : ¬ p true 3 4 := fun t => c601 h _x26 h10 t h18 h22 h2
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h24)
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c1497 h h23 h19 h21 h13 t h24 _x40 h3)
  have h27 : ¬ p false 1 5 := fun t => c782 h t h8 h14 h4 h25 h9
  have h28 : ¬ p false 0 5 := fun t => c662 h t h7 h14 h4 h25 h9
  have h29 : ¬ p true 5 6 := fun t => c589 h _x26 h10 h26 _x29 h18 t
  have h30 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h29)
  have h31 : ¬ p false 0 4 := fun t => c666 h t h7 h14 h30 h9 h25
  have h32 : ¬ p false 1 4 := fun t => c786 h t h8 h14 h30 h9 h25
  exact c5630 h h28 h0 h32 h27 h16 _x11 h30 h31 h25 h5 h14
theorem c9558 (_x33 : p true 2 3) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9555 h t _x1 _x40 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c9538 h t _x1 _x40 _x26 _x29)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 2 4 := fun t => c137 h _x26 h5 t _x33 _x29 h7
  have h12 : ¬ p true 2 6 := fun t => c373 h h2 _x26 h7 _x29 _x33 t
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : ¬ p false 0 3 := fun t => c664 h t h4 h14 h10 h8 h1
  have h16 : ¬ p false 1 3 := fun t => c784 h t h3 h14 h10 h8 h1
  have h17 : ¬ p false 3 6 := fun t => c9556 h t h16 h15 h13 h1 h0 h3 h4 h6 h8 h10
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c9557 h t _x33 _x1 _x40 _x26 _x29)
  have h20 : ¬ p false 0 5 := fun t => c438 h t h4 h3 h19 h10 h8
  have h21 : ¬ p false 2 3 := fun t => c746 h h19 h3 t h1 h8 h10
  have h22 : ¬ p false 3 4 := fun t => c766 h h19 h3 h6 h1 t h10
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c970 h _x1 t h20 h0 h16 h21 h22 h17)
  have h25 : ¬ p true 1 4 := fun t => c613 h h2 _x26 h7 t h23 h18
  have h26 : ¬ p false 1 4 := fun t => c5857 h h24 h4 h10 h6 t h19 h5 h23 h2 _x29
  exact c9 h h26 h25
theorem c9559 (_x18 : p false 3 6) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c746 h t _x7 _x12 _x17 _x19 _x20
  have h1 : ¬ p false 0 4 := fun t => c648 h t _x2 _x14 _x17 _x18 _x20
  have h2 : ¬ p false 0 3 := fun t => c652 h t _x2 _x14 _x19 _x20 _x18
  have h3 : ¬ p false 1 4 := fun t => c768 h t _x7 _x14 _x17 _x18 _x20
  have h4 : ¬ p false 1 3 := fun t => c772 h t _x7 _x14 _x19 _x20 _x18
  have h5 : ¬ p false 1 5 := fun t => c750 h t _x7 _x12 _x18 _x20 _x19
  have h6 : ¬ p false 0 5 := fun t => c630 h t _x2 _x12 _x18 _x20 _x19
  exact c862 h h2 h1 h6 _x6 h4 h3 h5 h0
theorem c9560 (_x28 : p true 1 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 0 6 := fun t => c9555 h t _x1 _x40 _x26 _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c9538 h t _x1 _x40 _x26 _x29)
  have h5 : ¬ p false 0 3 := fun t => c76 h t h0 h4 _x9 h1 h3
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c9558 h t _x1 _x40 _x26 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c748 h _x9 h4 h8 h3 t h10
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p false 1 6 := fun t => c746 h t h4 h8 h3 h1 h10
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h18 : ¬ p false 3 6 := fun t => c9559 h t h8 h3 h2 h4 h0 h17 h1 h10
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p true 3 4 := fun t => c601 h _x26 h16 t h19 h14 h15
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h22 : ¬ p true 2 5 := fun t => c9366 h h14 h16 h2 t h21 _x40 _x26 _x29
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c9533 h h12 t h20 h22 h19 h7 _x28 h16 _x40 _x26 _x29)
  exact c369 h _x26 h6 h19 h23 _x28 h15
theorem c9561 (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c9538 h t _x1 _x40 _x26 _x29)
  have h1 : ¬ p false 0 6 := fun t => c9555 h t _x1 _x40 _x26 _x29
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h1 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c9558 h t _x1 _x40 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c746 h t h0 h7 h2 h3 h5
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h14 : ¬ p false 3 6 := fun t => c9559 h t h7 h2 h1 h0 h13 h12 h3 h5
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c601 h _x26 h11 t h15 h9 h10
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h18 : ¬ p true 2 5 := fun t => c9366 h h9 h11 h1 t h17 _x40 _x26 _x29
  have h19 : ¬ p false 5 6 := fun t => c748 h _x9 h0 h7 h2 t h5
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c589 h _x26 h11 t _x29 h15 h20
  have h22 : ¬ p true 1 2 := fun t => c9560 h t _x9 _x1 _x40 _x26 _x29
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c1487 h h22 h6 h18 t h21 h16 _x40 h4)
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c1507 h t h22 h6 h18 h21 h16 _x40 h4)
  exact c343 h _x26 h24 h23 h15 _x29 h10
theorem c9562 (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c9538 h t _x1 _x40 _x26 _x29)
  have h8 : ¬ p false 0 6 := fun t => c9555 h t _x1 _x40 _x26 _x29
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h8 _x29)
  have h10 : ¬ p true 2 3 := fun t => c9558 h t _x1 _x40 _x26 _x29
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c746 h t h7 h11 h9 h1 h3
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p false 3 6 := fun t => c9559 h t h11 h9 h8 h7 h6 h4 h1 h3
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c601 h _x26 h5 t h15 h13 h0
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c9561 h t _x1 _x40 _x26 _x29
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c589 h _x26 h5 h19 _x29 h15 t
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : ¬ p false 1 3 := fun t => c776 h t h7 h4 h21 h3 h17
  have h23 : ¬ p false 1 5 := fun t => c744 h t h7 h11 h17 h3 h21
  have h24 : ¬ p false 0 3 := fun t => c656 h t h6 h4 h21 h3 h17
  have h25 : ¬ p false 0 5 := fun t => c624 h t h6 h11 h17 h3 h21
  have h26 : ¬ p false 0 4 := fun t => c628 h t h6 h11 h9 h21 h3
  exact c862 h h24 h26 h25 h8 h22 h18 h23 h12
theorem c9563 (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 _x33 _x29 _x32
  have h1 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t _x32 _x29 _x38
  have h2 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 _x33 _x29 _x32 t
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c1848 h _x25 t _x37 _x40 h0 h1 _x39 h2)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c8958 h _x37 _x38 _x35 h2 t h1 _x39 _x32 _x23 _x40 _x29)
  exact c91 h _x26 _x23 h4 h3 _x29 _x38
theorem c9564 (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c91 h _x26 _x23 t _x30 _x29 _x38
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1842 h _x25 h0 _x37 _x40 _x32 _x36 _x39 t)
  exact c7667 h _x23 _x36 h1 _x32 _x26 _x40 _x25 h0 _x28 _x29 _x30 _x38
theorem c9565 (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 1 4 := fun t => c9564 h t _x36 _x28 _x32 _x37 _x23 _x39 _x25 _x38 _x40 _x26 _x29
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c1847 h _x25 h1 _x37 _x40 _x32 _x36 _x39 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c1851 h _x25 h1 _x37 _x40 t _x32 _x36 _x39)
  exact c323 h h3 _x23 _x33 _x29 h0 h2
theorem c9566 (_x30 : p true 1 4) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 0 5 := fun t => c538 h t h2 h4 h0 h3 h1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 _x23
  have h8 : ¬ p true 2 4 := fun t => c91 h _x26 _x23 t _x30 _x29 h6
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c1844 h _x25 h8 _x37 _x40 _x27 _x32 _x39 t)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c7793 h h4 h7 _x35 h5 t h8 _x28 h9 _x29 _x30 _x17)
  exact c7832 h _x36 h7 h10 h0 h11 h8 _x28 h9 _x29 _x30 _x17
theorem c9567 (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 1 6 := fun t => c9563 h t _x37 _x35 h5 _x39 _x25 h4 _x33 _x40 _x26 _x29
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c538 h t h2 h7 h0 h3 h1
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : ¬ p false 1 5 := fun t => c530 h h9 h2 t h1 h3 h0
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 h5
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c9565 h t h13 h6 _x37 h5 _x39 _x25 h4 _x33 _x40 _x26 _x29)
  have h15 : ¬ p true 0 6 := fun t => c373 h t _x26 h12 _x29 _x33 h14
  have h16 : ¬ p true 1 4 := fun t => c9566 h t h15 h14 h13 h6 _x37 _x35 h5 _x39 _x25 _x17 _x40 _x26 _x29
  have h17 : ¬ p true 0 3 := fun t => c8361 h _x37 h15 h6 _x39 _x40 t h16 h5 _x25 h12 _x29
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c520 h h18 h2 _x9 h1 t h0
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c1535 h _x2 _x7 h11 t h8 h10 _x17 h19)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c1530 h _x2 _x7 h11 t h8 h10 _x17 h19)
  exact c180 h h18 h2 h7 h21 h20 h3
theorem c9568 (_x7 : p false 1 2) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 0 5 := fun t => c538 h t h2 h4 h0 h3 h1
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : ¬ p false 1 5 := fun t => c530 h h6 h2 t h1 h3 h0
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h8 h9
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h13 : ¬ p false 2 4 := fun t => c146 h h6 h2 _x7 t h3 h0
  have h14 : ¬ p false 2 6 := fun t => c150 h h11 h2 _x7 t h0 h3
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c1520 h _x2 h10 h13 h14 h5 h7 _x17 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h18 : ¬ p true 1 4 := fun t => c91 h _x26 h9 h15 t _x29 h8
  have h19 : ¬ p false 0 3 := fun t => c548 h t h2 h4 h16 h1 h3
  have h20 : ¬ p true 0 6 := fun t => c373 h t _x26 h12 _x29 _x33 h17
  have h21 : ¬ p true 0 3 := fun t => c8361 h _x37 h20 _x32 _x39 _x40 t h18 h9 _x25 h12 _x29
  exact c3 h h19 h21
theorem c9569 (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 1 6 := fun t => c9563 h t _x37 _x35 h0 _x39 _x25 h1 _x33 _x40 _x26 _x29
  have h3 : ¬ p false 1 2 := fun t => c9568 h t h2 _x37 _x2 _x39 _x25 _x17 _x33 _x40 _x26 _x29
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p false 1 4 := fun t => c9567 h h3 t _x37 _x35 _x2 _x39 _x25 _x17 _x33 _x40 _x26 _x29
  exact c7932 h h4 _x29 h5 _x17
theorem c9570 (_x32 : p true 1 6) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 1 4 := fun t => c87 h _x26 _x23 _x33 _x37 t h0
  have h2 : ¬ p true 2 4 := fun t => c95 h _x26 _x23 t _x37 _x29 h0
  have h3 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t _x32 _x29 _x38
  have h4 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 _x33 _x29 _x32 t
  exact c1853 h _x25 h1 h2 _x40 _x27 h3 _x39 h4
theorem c9571 (_x7 : ¬ p false 1 2) (_x37 : p true 3 4) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p true 1 4 := fun t => c87 h _x26 h1 _x33 _x37 t h0
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c95 h _x26 h1 t _x37 _x29 h0
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 h1
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 0 6 := fun t => c6045 h h0 h2 h4 _x40 h13 _x26 h1 h6 t _x29
  have h15 : ¬ p true 1 6 := fun t => c9570 h t h14 _x37 h1 _x39 _x25 h6 _x33 _x40 _x26 _x29
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c1856 h _x25 h2 h4 _x40 h14 h15 t _x39)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c1854 h _x25 h2 h4 _x40 h14 h15 _x39 t)
  have h19 : ¬ p true 0 3 := fun t => c345 h t h1 h17 h18 h0 _x29
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c532 h h20 h9 t h10 h12 h8
  have h22 : ¬ p false 5 6 := fun t => c520 h h20 h9 h3 h10 t h8
  have h23 : ¬ p false 2 6 := fun t => c168 h h20 h9 h3 h5 t h8
  have h24 : ¬ p false 0 5 := fun t => c578 h t h20 h8 h16 h3 h10
  exact c1530 h _x2 _x7 h7 h23 h24 h21 _x17 h22
theorem c9572 (_x37 : p true 3 4) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c95 h _x26 h0 t _x37 _x29 h4
  have h9 : ¬ p true 1 4 := fun t => c87 h _x26 h0 _x33 _x37 t h4
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c9571 h t _x37 _x2 _x39 _x25 _x17 _x33 _x40 _x26 _x29)
  have h12 : ¬ p false 5 6 := fun t => c382 h h2 h3 h11 h10 h5 t
  have h13 : ¬ p false 0 3 := fun t => c148 h t h3 h11 h10 h7 h1
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 1 6 := fun t => c325 h _x26 h0 _x33 _x29 t h14
  have h17 : ¬ p true 0 6 := fun t => c323 h t h0 _x33 _x29 h4 h14
  have h18 : ¬ p true 2 6 := fun t => c345 h h15 h0 t h14 h4 _x29
  exact c1856 h _x25 h9 h8 _x40 h17 h16 h18 _x39
theorem c9573 (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 h8
  have h10 : ¬ p true 3 4 := fun t => c9572 h t _x2 _x39 _x25 _x17 _x33 _x40 _x26 _x29
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p true 2 5 := fun t => c9569 h h10 t _x2 _x39 _x25 _x17 _x33 _x40 _x26 _x29
  have h13 : ¬ p false 1 5 := fun t => c530 h h1 h3 t h5 h11 h0
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p false 1 2 := fun t => c386 h h1 h3 t h14 h5 h7
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h16 _x29 t _x17)
  have h18 : ¬ p false 2 6 := fun t => c398 h h1 h3 h17 h5 h14 t
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 0 6 := fun t => c373 h t _x26 h4 _x29 _x33 h19
  have h21 : ¬ p true 1 6 := fun t => c339 h _x26 h8 h19 t _x29 h2
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 0 5 := fun t => c538 h t h3 h22 h0 h11 h5
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c1530 h _x2 h15 h9 h18 h23 h13 _x17 t)
  have h25 : ¬ p false 0 3 := fun t => c548 h t h3 h22 h24 h5 h11
  have h26 : ¬ p false 2 4 := fun t => c394 h h1 h3 h17 t h14 h24
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c3 h h25 t)
  have h28 : p true 2 4 := Classical.byContradiction (fun t => c13 h h26 t)
  have h29 : ¬ p true 1 4 := fun t => c119 h _x26 h27 _x33 h28 t h4
  exact c8361 h h10 h20 h21 _x39 _x40 h27 h29 h8 _x25 h4 _x29
theorem c9574 (_x28 : p true 1 2) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9573 h t _x39 _x25 _x17 _x33 _x40 _x26 _x29)
  have h4 : ¬ p false 0 3 := fun t => c4881 h h2 t h1 h3
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h9 : ¬ p false 2 6 := fun t => c172 h h3 h1 h8 h0 h6 t
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c373 h t _x26 h7 _x29 _x33 h10
  have h12 : ¬ p true 1 6 := fun t => c361 h _x26 h5 _x33 h10 t h7
  have h13 : ¬ p true 5 6 := fun t => c349 h _x26 h5 _x29 _x28 h10 t
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c1844 h _x25 t _x37 _x40 h11 h12 _x39 h13)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1849 h _x25 t _x37 _x40 h11 h12 _x39 h13)
  exact c119 h _x26 h5 _x33 h14 h15 h7
theorem c9575 (_x37 : ¬ p true 3 4) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9573 h t _x39 _x25 _x17 _x33 _x40 _x26 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 1 5 := fun t => c530 h h3 h4 t h5 h8 h1
  have h10 : ¬ p true 1 2 := fun t => c9574 h t _x37 _x39 _x25 _x17 _x33 _x40 _x26 _x29
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c142 h h3 h4 h11 t h8 h7
  have h13 : ¬ p false 1 3 := fun t => c192 h h2 h0 h11 t h1 h7
  have h14 : ¬ p false 2 4 := fun t => c146 h h3 h4 h11 t h8 h1
  have h15 : ¬ p false 2 6 := fun t => c150 h h2 h4 h11 t h1 h8
  have h16 : ¬ p false 1 4 := fun t => c194 h h3 h0 h11 t h8 h1
  have h17 : ¬ p false 1 6 := fun t => c198 h h2 h0 h11 t h1 h8
  exact c1162 h h13 h16 h9 h17 h12 h14 _x14 h15
theorem c9576 (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 _x33 _x29 _x32
  have h1 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t _x35
  have h2 : ¬ p true 5 6 := fun t => c357 h _x26 _x24 _x33 _x28 _x32 t
  exact c1853 h _x25 _x30 _x34 _x40 h0 h1 _x39 h2
theorem c9577 (_x28 : p true 1 2) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 0 3 := fun t => c4881 h h1 t h0 _x2
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 2 4 := fun t => c125 h _x26 h3 _x37 t _x28 h4
  have h7 : ¬ p true 1 4 := fun t => c123 h _x26 h3 _x37 t _x28 _x35
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : ¬ p true 1 6 := fun t => c9576 h t h7 h6 _x28 _x35 h3 _x39 _x25 _x33 _x40 _x26 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c9265 h h6 _x39 t _x33 _x25 h3 h9 _x28 _x35 _x40 _x26 _x29
  have h12 : ¬ p false 5 6 := fun t => c428 h _x2 h0 h10 t h5 h8
  exact c21 h h12 h11
theorem c9578 (_x15 : p false 2 6) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t _x18 _x20
  have h1 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 _x15 _x18 t
  have h2 : ¬ p false 0 5 := fun t => c390 h t _x1 _x7 _x15 _x20 _x19
  have h3 : ¬ p false 5 6 := fun t => c392 h _x4 _x1 _x7 _x15 t _x19
  exact c1685 h _x3 _x8 h0 h1 h2 _x10 _x14 h3
theorem c9579 (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c9573 h t _x39 _x25 _x17 _x33 _x40 _x26 _x29)
  have h3 : ¬ p false 0 3 := fun t => c4881 h h1 t h0 h2
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c9575 h t _x14 _x39 _x25 _x17 _x33 _x40 _x26 _x29)
  have h13 : ¬ p true 1 2 := fun t => c9577 h t h12 h11 h2 _x39 _x25 _x33 _x40 _x26 _x29
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c434 h h6 h2 h14 t h8 h10
  have h16 : ¬ p false 1 3 := fun t => c192 h h1 h2 h14 t h5 h10
  have h17 : ¬ p false 2 3 := fun t => c144 h h1 h0 h14 t h5 h10
  have h18 : ¬ p false 2 6 := fun t => c9578 h t h16 h15 h14 _x14 h3 h5 h1 h0 h8 h10
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c361 h _x26 h4 _x33 h19 t h7
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c440 h h1 h2 h14 h21 t h8
  have h23 : ¬ p false 3 4 := fun t => c198 h h1 h2 h14 h21 h5 t
  have h24 : ¬ p false 0 5 := fun t => c438 h t h2 h14 h21 h10 h8
  exact c1685 h h3 h16 h17 h23 h24 h15 _x14 h22
theorem c9580 (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9573 h t _x39 _x25 _x17 _x33 _x40 _x26 _x29)
  have h8 : ¬ p false 0 3 := fun t => c4881 h h0 t h2 h7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c9579 h t _x39 _x25 _x17 _x33 _x40 _x26 _x29)
  have h11 : ¬ p false 1 6 := fun t => c424 h h7 h2 t h6 h4 h10
  have h12 : ¬ p false 1 2 := fun t => c386 h h1 h2 t h10 h4 h6
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h15 : ¬ p true 2 6 := fun t => c361 h _x26 h9 _x33 t h13 h3
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h14 _x29 t _x17)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  exact c398 h h1 h2 h16 h4 h10 h17
theorem c9581 (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 2 4 := fun t => c9404 h t _x42 _x27 _x36 _x32 _x38 _x23 _x25 _x40 _x26 _x29
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c1845 h _x25 h1 t _x40 _x27 _x32 _x36 _x42)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c1855 h _x25 t h1 _x40 _x27 _x32 _x36 _x42)
  exact c87 h _x26 _x23 _x33 h2 h3 h0
theorem c9582 (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 _x7 _x15 t _x16
  have h1 : ¬ p false 1 3 := fun t => c258 h _x6 _x4 _x16 t _x7 _x15
  have h2 : ¬ p false 0 3 := fun t => c152 h t _x1 _x7 _x15 _x20 _x16
  exact c1680 h h2 h1 _x12 h0 _x5 _x10 _x14 _x21
theorem c9583 (_x18 : p false 3 6) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c162 h _x4 _x1 t _x18 _x15 _x13
  have h1 : ¬ p false 0 3 := fun t => c168 h t _x1 _x9 _x13 _x15 _x18
  exact c9578 h _x15 h0 _x10 _x7 _x14 h1 _x18 _x4 _x1 _x19 _x20
theorem c9584 (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c9580 h t _x25 _x17 _x33 _x40 _x26 _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h10 : ¬ p true 1 6 := fun t => c329 h _x26 _x23 _x33 h0 t h5
  have h11 : ¬ p true 2 6 := fun t => c343 h _x26 _x23 t h0 _x29 h5
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : ¬ p false 2 5 := fun t => c420 h h1 h4 h12 h13 t h6
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 0 6 := fun t => c331 h t _x23 h15 h5 _x29 h0
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c9581 h t h16 h11 h10 _x23 _x25 h3 _x33 _x40 _x26 _x29)
  have h18 : ¬ p true 1 2 := fun t => c313 h _x26 _x23 t _x29 h0 h17
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h20 : ¬ p false 0 5 := fun t => c390 h t h4 h19 h13 h8 h6
  have h21 : ¬ p false 5 6 := fun t => c392 h h1 h4 h19 h13 t h6
  have h22 : ¬ p false 1 5 := fun t => c482 h h2 h1 h6 t h19 h13
  have h23 : ¬ p false 3 4 := fun t => c9582 h t h22 h21 h20 h19 h14 h13 h9 h1 h2 h4 h8
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h25 : ¬ p true 2 4 := fun t => c95 h _x26 _x23 t h24 _x29 h5
  have h26 : ¬ p true 1 4 := fun t => c87 h _x26 _x23 _x33 h24 t h5
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  have h28 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h26)
  have h29 : ¬ p false 3 6 := fun t => c9583 h t h28 h27 h22 h19 h14 h13 h1 h4 h6 h8
  have h30 : p false 1 3 := Classical.byContradiction (fun t => c1665 h t h9 h23 h29 h20 h22 h14 h21)
  have h31 : p false 0 3 := Classical.byContradiction (fun t => c1670 h t h9 h23 h29 h20 h22 h14 h21)
  exact c232 h h1 h31 h30 h12 h13 h27
theorem c9585 (_x16 : p false 3 4) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c398 h _x6 _x1 _x9 _x19 t _x15
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c6337 h _x11 _x16 _x15 _x1 _x3 _x9 _x19 h0 t _x2)
  exact c170 h _x6 _x1 _x9 _x16 h1 _x15
theorem c9586 (_x28 : p true 1 2) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t h0 _x2
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h9 : ¬ p true 2 6 := fun t => c369 h _x26 h2 _x39 t _x28 h4
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c412 h _x2 h0 t h5 h7 h10
  have h12 : ¬ p false 2 5 := fun t => c398 h h3 h0 h8 h5 t h10
  have h13 : ¬ p false 5 6 := fun t => c400 h _x2 h0 h8 h5 t h10
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : ¬ p true 1 6 := fun t => c367 h _x26 h2 _x39 t _x28 h14
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c458 h t _x2 h10 h16 h8 h5
  have h18 : ¬ p false 3 4 := fun t => c9585 h t h16 h10 h8 h1 _x2 h3 h0 h5
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c125 h _x26 h2 h19 t _x28 h4
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c8237 h _x2 h0 h21 _x39 h10 t h5 _x28 h14 _x4 _x26 _x29
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c6363 h h13 h17 h22 h18 h0 h10 h7 h1 h12 t _x2)
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c1675 h h1 t h18 h22 h17 h11 h12 h13)
  exact c154 h h3 h0 h24 h23 h21 h7
theorem c9587 (_x15 : p false 2 6) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c142 h _x6 _x1 _x7 t _x16 _x20
  have h1 : ¬ p false 2 5 := fun t => c386 h _x6 _x1 _x7 t _x19 _x20
  have h2 : ¬ p false 0 5 := fun t => c390 h t _x1 _x7 _x15 _x20 _x19
  have h3 : ¬ p false 5 6 := fun t => c392 h _x4 _x1 _x7 _x15 t _x19
  exact c9582 h _x16 _x10 h3 h2 _x7 h1 _x15 h0 _x4 _x6 _x1 _x20
theorem c9588 (_x16 : p false 3 4) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c434 h _x6 _x2 _x7 t _x19 _x20
  have h1 : ¬ p false 2 5 := fun t => c386 h _x6 _x1 _x7 t _x19 _x20
  have h2 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p false 2 6 := fun t => c9587 h t _x16 h0 _x7 _x4 _x6 _x1 _x19 _x20
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c361 h _x26 h3 _x33 h5 t _x31
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c440 h _x4 _x2 _x7 h7 t _x19
  have h9 : ¬ p false 0 5 := fun t => c438 h t _x2 _x7 h7 _x20 _x19
  exact c9309 h _x16 h8 h9 _x2 _x4 h7 _x7 h0 _x6 h1 _x20
theorem c9589 (_x32 : p true 1 6) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c9588 h t _x7 _x2 _x4 _x6 _x33 _x1 _x31 _x19 _x20 _x26
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : ¬ p false 2 5 := fun t => c386 h _x6 _x1 _x7 t _x19 _x20
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p false 1 5 := fun t => c434 h _x6 _x2 _x7 t _x19 _x20
  have h5 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c361 h _x26 h6 _x33 t _x32 _x31
  have h8 : ¬ p true 2 4 := fun t => c853 h _x32 _x31 h3 t h1 _x39
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : ¬ p false 0 5 := fun t => c390 h t _x1 _x7 h9 _x20 _x19
  have h12 : ¬ p false 5 6 := fun t => c392 h _x4 _x1 _x7 h9 t _x19
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c835 h _x32 t h1 _x33 h3 h13
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c9583 h t h15 h10 h4 _x7 h2 h9 _x4 _x1 _x19 _x20
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c6363 h h12 h11 h16 h0 _x1 h9 _x20 h5 h2 t _x2)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c1675 h h5 t h0 h16 h11 h4 h2 h12)
  exact c154 h _x6 _x1 h18 h17 h10 _x20
theorem c9590 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c9578 h _x15 t _x10 _x7 _x14 h0 _x18 _x4 _x1 _x19 _x20)
  exact c192 h _x4 _x2 _x7 h1 _x18 _x20
theorem c9591 (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x16 : ¬ p false 3 4) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : ¬ p false 3 6 := fun t => c9590 h t _x15 _x10 _x14 _x7 _x2 _x4 _x1 _x19 _x20
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c6363 h _x21 _x5 h1 _x16 _x1 _x15 _x20 h0 _x14 t _x2)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c1675 h h0 t _x16 h1 _x5 _x10 _x14 _x21)
  exact c156 h _x4 _x1 h3 h2 _x15 _x20
theorem c9592 (_x18 : p false 3 6) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t _x18 _x20
  exact c9311 h _x18 h0 _x13 _x16 _x21 _x5 _x2 _x4 _x11 _x7 _x10 _x14 _x20
theorem c9593 (_x25 : ¬ p true 0 4) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c9580 h t _x25 _x17 _x33 _x40 _x26 _x29)
  have h8 : ¬ p true 0 2 := fun t => c9584 h t _x25 _x17 _x33 _x40 _x26 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c4881 h h6 t h1 h9
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c9586 h t h9 h7 h6 _x17 _x40 _x26 _x29
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c386 h h0 h1 h13 t h3 h5
  have h15 : ¬ p false 1 5 := fun t => c434 h h0 h9 h13 t h3 h5
  have h16 : ¬ p false 3 4 := fun t => c9588 h t h13 h9 h6 h0 _x33 h1 h2 h3 h5 _x26
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c9589 h t h13 h9 h7 h6 h0 _x33 h1 h2 h3 h5 _x26
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 5 6 := fun t => c440 h h6 h9 h13 h19 t h3
  have h21 : ¬ p false 0 5 := fun t => c438 h t h9 h13 h19 h5 h3
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h23 : ¬ p false 2 6 := fun t => c9591 h t h21 h20 h16 h15 h14 h13 h9 h6 h1 h3 h5
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h25 : ¬ p true 2 4 := fun t => c685 h _x26 h11 h17 t h24 h22
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  have h27 : ¬ p false 3 6 := fun t => c9592 h t h26 h21 h20 h19 h16 h15 h14 h13 h9 h6 h1 h5
  have h28 : p false 1 3 := Classical.byContradiction (fun t => c1675 h h10 t h16 h27 h21 h15 h14 h20)
  have h29 : p false 2 3 := Classical.byContradiction (fun t => c1670 h h10 t h16 h27 h21 h15 h14 h20)
  exact c4666 h h5 h29 h26 h14 h28 h6 h9 h1
theorem c9594 (_x2 : ¬ p false 0 2) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c9593 h t _x17 _x33 _x40 _x26 _x29)
  have h5 : ¬ p true 2 4 := fun t => c137 h _x26 h4 t _x33 _x29 h3
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p true 1 4 := fun t => c133 h _x26 h4 t _x29 _x33 _x35
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c166 h h2 h1 h8 h6 t h0
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h13 : ¬ p true 3 4 := fun t => c99 h h4 h12 _x35 h3 _x29 t
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c530 h h2 h1 t h11 h14 h0
  have h16 : ¬ p false 1 2 := fun t => c146 h h2 h1 t h6 h14 h0
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h16 t)
  have h18 : ¬ p true 0 6 := fun t => c6045 h h3 h7 h5 _x40 h17 _x26 h12 h10 t _x29
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c9459 h _x39 t h18 h13 h7 h5 _x33 h12 _x40 _x26 _x29)
  have h20 : ¬ p true 1 6 := fun t => c339 h _x26 h12 h19 t _x29 h10
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p true 0 3 := fun t => c9231 h h18 h7 h13 h5 t _x39 h20 h17 _x40 _x26 _x29
  have h23 : ¬ p false 0 5 := fun t => c538 h t h1 h21 h0 h14 h11
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h25 : ¬ p false 5 6 := fun t => c520 h h24 h1 h8 h11 t h0
  have h26 : ¬ p false 2 6 := fun t => c6378 h _x26 h17 t h0 h4 h1 h24 _x33 h10 _x29
  exact c1530 h _x2 h16 h9 h26 h23 h15 _x17 h25
theorem c9595 (_x37 : ¬ p true 3 4) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c9593 h t _x17 _x33 _x40 _x26 _x29)
  have h1 : ¬ p true 1 4 := fun t => c133 h _x26 h0 t _x29 _x33 _x35
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : ¬ p true 2 4 := fun t => c137 h _x26 h0 t _x33 _x29 h3
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 1 6 := fun t => c184 h _x2 h7 t _x18 h9 h5
  have h11 : ¬ p false 2 6 := fun t => c172 h _x2 h7 h2 h9 _x18 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h14 : ¬ p true 0 2 := fun t => c339 h _x26 t h13 h12 _x29 h6
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c3480 h h14 t h3 h1 h8 _x33 _x37 h12 _x29 h4 h13 _x35)
  exact c299 h _x26 h15 h12 h13 _x33 h6
theorem c9596 (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9593 h t _x17 _x33 _x40 _x26 _x29)
  have h3 : ¬ p true 2 4 := fun t => c137 h _x26 h2 t _x33 _x29 h1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 1 4 := fun t => c133 h _x26 h2 t _x29 _x33 h10
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c166 h h5 h6 h12 h4 t h0
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c9594 h t h10 _x39 _x17 _x33 _x40 _x26 _x29)
  have h15 : ¬ p false 1 3 := fun t => c164 h h14 h6 t h0 h9 h4
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c9595 h t h14 h10 h0 _x17 _x33 _x40 _x26 _x29)
  have h17 : ¬ p true 1 2 := fun t => c141 h _x26 h2 h16 _x33 t h1
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c434 h h5 h14 h18 t h7 h9
  have h20 : ¬ p false 5 6 := fun t => c382 h h5 h6 h18 h4 h7 t
  have h21 : ¬ p false 3 4 := fun t => c146 h h5 h6 h18 h4 t h0
  have h22 : ¬ p false 0 3 := fun t => c148 h t h6 h18 h4 h9 h0
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c1685 h h22 h15 h13 h21 t h19 _x14 h20)
  have h25 : ¬ p true 1 6 := fun t => c597 h _x26 h2 h16 _x29 t h23
  have h26 : ¬ p false 1 6 := fun t => c500 h h5 h24 h7 h4 h18 t
  exact c11 h h26 h25
theorem c9597 (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c9593 h t _x17 _x33 _x40 _x26 _x29)
  have h2 : ¬ p true 2 4 := fun t => c137 h _x26 h1 t _x33 _x29 h0
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c9596 h t _x39 _x17 _x33 _x40 _x26 _x29)
  have h11 : ¬ p false 1 2 := fun t => c386 h h4 h5 t h10 h6 h8
  have h12 : ¬ p false 1 5 := fun t => c406 h h4 h5 t h10 h3 h8
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h13 _x29 t _x17)
  have h15 : ¬ p true 3 4 := fun t => c141 h _x26 h1 t _x33 h13 h0
  have h16 : ¬ p false 2 3 := fun t => c166 h h4 h5 h14 h3 t h9
  have h17 : ¬ p false 2 6 := fun t => c398 h h4 h5 h14 h6 h10 t
  have h18 : ¬ p false 5 6 := fun t => c394 h h4 h5 h14 h3 h10 t
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h20 : ¬ p false 0 2 := fun t => c650 h h4 t h10 h6 h19 h9
  have h21 : ¬ p false 0 5 := fun t => c732 h h4 t h10 h3 h19 h9
  exact c1530 h h20 h11 h16 h17 h21 h12 _x17 h18
theorem c9598 (_x23 : p true 0 2) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c9593 h t _x17 _x33 _x40 _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 1 4 := fun t => c133 h _x26 h0 t _x29 _x33 h1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c9597 h t _x17 _x33 _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : ¬ p true 2 4 := fun t => c137 h _x26 h0 t _x33 _x29 h4
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h8 _x23
  have h12 : ¬ p true 1 6 := fun t => c329 h _x26 _x23 _x33 h3 t h4
  have h13 : ¬ p true 2 6 := fun t => c343 h _x26 _x23 t h3 _x29 h4
  have h14 : ¬ p true 3 4 := fun t => c99 h h0 _x23 h1 h4 _x29 t
  have h15 : ¬ p true 0 6 := fun t => c331 h t _x23 h1 h4 _x29 h3
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c1840 h h2 h5 h14 _x40 h15 h12 h13 t)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h20 : ¬ p false 0 5 := fun t => c418 h t h9 h16 h18 h6 h10
  have h21 : ¬ p true 1 2 := fun t => c313 h _x26 _x23 t _x29 h3 h17
  have h22 : ¬ p false 1 5 := fun t => c410 h h7 h9 t h10 h6 h18
  have h23 : ¬ p false 1 3 := fun t => c158 h h7 h9 t h19 h6 h18
  have h24 : ¬ p false 0 3 := fun t => c180 h t h9 h16 h18 h6 h19
  have h25 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h21)
  have h26 : ¬ p false 5 6 := fun t => c382 h h7 h9 h25 h6 h10 t
  have h27 : ¬ p false 3 6 := fun t => c146 h h7 h9 h25 h6 h19 t
  exact c1680 h h24 h23 h11 h27 h20 h22 _x14 h26
theorem c9599 (_x32 : p true 1 6) (_x27 : ¬ p true 0 6) (_x28 : p true 1 2) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c367 h _x26 t _x39 _x32 _x28 _x35
  have h1 : ¬ p true 0 1 := fun t => c303 h _x26 t _x32 _x39 _x33 _x35
  exact c1054 h h1 _x23 h0 _x27 _x30 _x34 _x40 _x41
theorem c9600 (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c9598 h t _x14 _x17 _x33 _x40 _x26 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9593 h t _x17 _x33 _x40 _x26 _x29)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 1 4 := fun t => c133 h _x26 h2 t _x29 _x33 h3
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c9597 h t _x17 _x33 _x40 _x26 _x29)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : ¬ p true 2 4 := fun t => c137 h _x26 h2 t _x33 _x29 h7
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h14 : ¬ p true 3 4 := fun t => c141 h _x26 h2 t _x33 _x28 h7
  have h15 : ¬ p true 0 6 := fun t => c371 h t _x26 h7 _x28 _x33 h6
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : ¬ p false 3 6 := fun t => c9595 h h14 h1 h3 t _x17 _x33 _x40 _x26 _x29
  have h18 : ¬ p true 1 6 := fun t => c9599 h t h15 _x28 h0 h4 h3 h6 h8 _x33 _x40 h13 _x26
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c446 h h10 h1 h9 h12 t h19
  have h21 : ¬ p false 5 6 := fun t => c428 h h1 h11 h19 t h12 h9
  have h22 : ¬ p false 1 3 := fun t => c214 h h10 h1 h9 h16 t h19
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h24 : ¬ p false 2 6 := fun t => c8266 h h5 h21 h22 h16 t h20 h1 h19 h10 h17 h12
  have h25 : ¬ p true 2 6 := fun t => c3521 h h7 h6 _x28 _x40 h13 h4 _x33 _x29 h23 h8 t h3
  exact c15 h h24 h25
theorem c9601 (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c9593 h t _x17 _x33 _x40 _x26 _x29)
  have h5 : ¬ p true 2 4 := fun t => c137 h _x26 h4 t _x33 _x29 h3
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p true 1 2 := fun t => c9600 h t _x14 _x17 _x33 _x40 _x26 _x29
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c382 h h1 h2 h8 h6 h0 t
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c9598 h t _x14 _x17 _x33 _x40 _x26 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : ¬ p true 1 4 := fun t => c133 h _x26 h4 t _x29 _x33 h13
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c9597 h t _x17 _x33 _x40 _x26 _x29)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h17 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h19 : ¬ p true 3 4 := fun t => c597 h _x26 h4 t _x29 _x32 h10
  have h20 : ¬ p true 2 6 := fun t => c3374 h _x33 h19 h13 h3 h15 h14 _x40 h17 h16 _x29 _x32 t
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h22 : ¬ p false 3 6 := fun t => c9595 h h19 h12 h13 t _x17 _x33 _x40 _x26 _x29
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h24 : ¬ p false 2 3 := fun t => c142 h h1 h2 h8 t h21 h18
  have h25 : ¬ p false 0 3 := fun t => c152 h t h2 h8 h23 h18 h21
  have h26 : ¬ p false 0 5 := fun t => c390 h t h2 h8 h23 h18 h0
  exact c6336 h h18 h26 h22 h21 h9 h23 h2 h25 h0 _x14 h24 h12
theorem c9602 (_x37 : ¬ p true 3 4) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 1 2 := fun t => c9600 h t _x14 _x17 _x33 _x40 _x26 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c9593 h t _x17 _x33 _x40 _x26 _x29)
  have h6 : ¬ p true 2 4 := fun t => c137 h _x26 h5 t _x33 _x29 h4
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 1 6 := fun t => c9601 h t _x14 _x17 _x33 _x40 _x26 _x29
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c500 h h3 t h0 h7 h2 h9
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h12 : ¬ p false 5 6 := fun t => c382 h h3 h11 h2 h7 h0 t
  have h13 : ¬ p true 0 2 := fun t => c9598 h t _x14 _x17 _x33 _x40 _x26 _x29
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c434 h h3 h14 h2 t h0 h16
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h20 : ¬ p false 3 6 := fun t => c9595 h _x37 h14 h18 t _x17 _x33 _x40 _x26 _x29
  have h21 : ¬ p false 2 3 := fun t => c142 h h3 h11 h2 t h19 h16
  have h22 : ¬ p false 1 3 := fun t => c190 h h3 h14 h2 t h19 h16
  have h23 : ¬ p false 0 3 := fun t => c200 h t h14 h2 h9 h16 h19
  exact c1680 h h23 h22 h21 h20 h10 h17 _x14 h12
theorem c9603 (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c9593 h t _x17 _x33 _x40 _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c9597 h t _x17 _x33 _x40 _x26 _x29)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c9602 h t _x14 _x17 _x33 _x40 _x26 _x29)
  have h4 : ¬ p true 2 6 := fun t => c721 h _x26 h0 h3 h2 t h1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 1 2 := fun t => c9600 h t _x14 _x17 _x33 _x40 _x26 _x29
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h11 : ¬ p true 2 4 := fun t => c137 h _x26 h0 t _x33 _x29 h10
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p true 1 6 := fun t => c9601 h t _x14 _x17 _x33 _x40 _x26 _x29
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c500 h h9 t h6 h12 h8 h14
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h17 : ¬ p false 5 6 := fun t => c382 h h9 h16 h8 h12 h6 t
  have h18 : ¬ p true 0 2 := fun t => c9598 h t _x14 _x17 _x33 _x40 _x26 _x29
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h20 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h22 : ¬ p false 1 5 := fun t => c434 h h9 h19 h8 t h6 h21
  have h23 : ¬ p true 1 4 := fun t => c133 h _x26 h0 t _x29 _x33 h1
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  have h25 : ¬ p false 2 3 := fun t => c166 h h9 h16 h24 h12 t _x18
  have h26 : ¬ p false 0 3 := fun t => c6381 h _x26 h10 h5 _x18 h0 h16 t h1 _x33 _x29
  have h27 : ¬ p false 3 4 := fun t => c146 h h9 h16 h8 h12 t _x18
  have h28 : ¬ p false 1 3 := fun t => c164 h h19 h16 t _x18 h21 h12
  exact c1685 h h26 h28 h25 h27 h15 h22 _x14 h17
theorem c9604 (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c434 h _x6 _x2 _x7 t _x19 _x20
  have h1 : ¬ p false 1 3 := fun t => c190 h _x6 _x2 _x7 t _x16 _x20
  exact c8266 h _x9 _x21 h1 _x16 _x15 h0 _x2 _x11 _x6 _x18 _x19
theorem c9605 (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x20 : p false 4 6) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c1670 h t _x12 _x16 _x18 _x5 _x10 _x14 _x21)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1665 h t _x12 _x16 _x18 _x5 _x10 _x14 _x21)
  exact c226 h _x6 h0 h1 _x7 _x13 _x20
theorem c9606 (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c9597 h t _x17 _x33 _x40 _x26 _x29)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9593 h t _x17 _x33 _x40 _x26 _x29)
  have h3 : ¬ p true 2 4 := fun t => c137 h _x26 h2 t _x33 _x29 h1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 1 4 := fun t => c133 h _x26 h2 t _x29 _x33 h10
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p true 0 2 := fun t => c9598 h t _x14 _x17 _x33 _x40 _x26 _x29
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p true 1 2 := fun t => c9600 h t _x14 _x17 _x33 _x40 _x26 _x29
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c434 h h5 h14 h16 t h7 h9
  have h18 : ¬ p false 5 6 := fun t => c382 h h5 h6 h16 h4 h7 t
  have h19 : ¬ p true 1 6 := fun t => c9601 h t _x14 _x17 _x33 _x40 _x26 _x29
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c500 h h5 t h7 h4 h16 h20
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c9602 h t _x14 _x17 _x33 _x40 _x26 _x29)
  have h23 : ¬ p true 2 6 := fun t => c721 h _x26 h2 h22 h0 t h10
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h25 : ¬ p false 3 6 := fun t => c9603 h t _x14 _x17 _x33 _x40 _x26 _x29
  have h26 : ¬ p false 3 4 := fun t => c9604 h t h25 h24 h20 h18 h16 h14 h12 h5 h7 h9
  have h27 : p false 2 3 := Classical.byContradiction (fun t => c9605 h t h26 h25 h21 h18 h17 h16 _x14 h4 h5 h9)
  have h28 : ¬ p false 0 3 := fun t => c174 h t h6 h12 h9 h24 h27
  have h29 : ¬ p false 1 3 := fun t => c202 h h5 h14 h27 t h12 h9
  exact c1675 h h28 h29 h26 h25 h21 h17 _x14 h18
theorem c9607 (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c9593 h t _x17 _x33 _x40 _x26 _x29)
  have h8 : ¬ p true 2 4 := fun t => c137 h _x26 h7 t _x33 _x29 h1
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c9597 h t _x17 _x33 _x40 _x26 _x29)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c9606 h t _x17 _x33 _x40 _x26 _x29)
  have h12 : ¬ p false 1 2 := fun t => c386 h h6 h0 t h11 h2 h4
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h13 _x29 t _x17)
  have h15 : ¬ p true 3 4 := fun t => c141 h _x26 h7 t _x33 h13 h1
  have h16 : ¬ p false 2 6 := fun t => c398 h h6 h0 h14 h2 h11 t
  have h17 : ¬ p false 5 6 := fun t => c394 h h6 h0 h14 h9 h11 t
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  exact c3946 h _x29 h18 h3 h1 h8 h13 _x40 h15 h19 h5 h10 _x33
theorem c9608 (_x36 : ¬ p true 2 6) (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p true 3 4 := fun t => c87 h _x26 h0 _x33 t h1 _x31
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c1843 h _x25 t h2 _x40 _x27 _x36 _x39 _x42)
  have h8 : ¬ p false 2 3 := fun t => c724 h h3 h4 h5 _x17 t h6
  have h9 : ¬ p true 0 3 := fun t => c119 h _x26 t _x33 h7 h1 _x31
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c1166 h _x8 _x9 _x10 _x11 _x2 h8 t _x14)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  exact c694 h h3 h11 _x17 h5 h10 h6
theorem c9609 (_x15 : p false 2 6) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c724 h _x6 _x4 _x19 _x17 t _x15
  have h1 : ¬ p false 2 4 := fun t => c694 h _x6 _x3 _x17 _x19 t _x15
  exact c1166 h _x8 _x9 _x10 _x11 _x2 h0 h1 _x14
theorem c9610 (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p false 1 5 := fun t => c528 h h1 h4 t h3 h9 h8
  have h11 : ¬ p false 1 6 := fun t => c540 h h1 h4 t h9 h3 h6
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c377 h t _x26 h2 _x33 _x29 h12
  have h14 : ¬ p true 5 6 := fun t => c325 h _x26 h0 _x33 _x29 h12 t
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 1 3 := fun t => c506 h h15 h4 t h3 h6 h8
  have h18 : ¬ p false 1 4 := fun t => c518 h h15 h4 t h6 h3 h9
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c9608 h t h18 h17 h14 h13 h11 h10 _x39 _x2 _x25 _x14 h3 _x33 h5 _x40 _x26)
  have h20 : ¬ p true 0 3 := fun t => c361 h _x26 t _x33 h19 h12 h5
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 2 6 := fun t => c9609 h t h21 h18 h17 h15 h11 h10 _x2 h1 _x14 h3 h6
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c1164 h h17 h18 h10 h11 _x2 t _x14 h22)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c1163 h h17 h18 h10 h11 _x2 t _x14 h22)
  exact c670 h h15 h21 h23 h24 h6 h16
theorem c9611 (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c9610 h t _x2 _x25 _x14 _x33 _x40 _x26 _x29)
  have h6 : ¬ p true 0 6 := fun t => c371 h t _x26 h3 _x28 _x33 h5
  have h7 : ¬ p true 1 6 := fun t => c329 h _x26 h4 _x33 h5 t h3
  have h8 : ¬ p true 2 6 := fun t => c343 h _x26 h4 t h5 _x29 h3
  have h9 : ¬ p true 5 6 := fun t => c313 h _x26 h4 _x28 _x29 h5 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : ¬ p false 3 4 := fun t => c546 h h0 h2 h10 h11 h1 t
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c95 h _x26 h4 t h13 _x29 h3
  have h15 : ¬ p true 1 4 := fun t => c87 h _x26 h4 _x33 h13 t h3
  exact c1855 h _x25 h15 h14 _x40 h6 h7 h8 h9
theorem c9612 (_x18 : p false 3 6) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p false 1 6 := fun t => c540 h _x4 _x1 t _x18 _x17 _x19
  have h3 : ¬ p false 2 6 := fun t => c660 h _x4 _x2 t _x18 _x17 _x19
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  exact c361 h _x26 h1 _x33 h5 h4 _x31
theorem c9613 (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : ¬ p false 0 5 := fun t => c542 h t _x1 _x11 _x20 _x16 _x17
  have h2 : ¬ p false 5 6 := fun t => c546 h _x4 _x1 _x11 t _x17 _x16
  exact c6336 h _x20 h1 _x18 _x16 h2 _x15 _x1 h0 _x19 _x14 _x12 _x2
theorem c9614 (_x25 : ¬ p true 0 4) (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c9611 h t _x25 _x28 _x14 _x33 _x40 _x26 _x29)
  have h9 : ¬ p false 0 3 := fun t => c4881 h h7 t h2 h8
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p false 3 6 := fun t => c9612 h t h8 h7 h1 _x33 h2 h3 h4 _x26
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c371 h t _x26 h3 _x28 _x33 h12
  have h14 : ¬ p true 2 6 := fun t => c369 h _x26 h10 h12 t _x28 h3
  have h15 : ¬ p true 1 6 := fun t => c367 h _x26 h10 h12 t _x28 h0
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : ¬ p false 1 3 := fun t => c506 h h16 h2 t h1 h4 h6
  have h20 : ¬ p false 2 3 := fun t => c626 h h16 h8 t h1 h4 h6
  have h21 : ¬ p false 3 4 := fun t => c9613 h t h20 h18 h17 h11 h8 h7 _x14 h1 h2 h4 h6
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : ¬ p true 2 4 := fun t => c125 h _x26 h10 h22 t _x28 h3
  have h24 : ¬ p true 1 4 := fun t => c123 h _x26 h10 h22 t _x28 h0
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  have h27 : ¬ p false 0 5 := fun t => c418 h t h2 h18 h17 h25 h4
  exact c6360 h h27 h19 h7 h21 h26 h2 h17 h6 h9 _x14 h20 h8
theorem c9615 (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p false 0 6 := fun t => c518 h t h2 h0 h4 h1 h5
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c373 h h7 _x26 h3 _x29 _x33 t
  have h9 : ¬ p true 5 6 := fun t => c323 h h7 _x23 _x33 _x29 h3 t
  have h10 : ¬ p true 1 6 := fun t => c377 h h7 _x26 _x35 _x33 _x29 t
  exact c1837 h _x30 _x34 _x37 _x40 h10 h8 _x39 h9
theorem c9616 (_x23 : p true 0 2) (_x25 : p true 0 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 3 4 := fun t => c141 h _x26 _x25 t _x33 _x28 h0
  have h2 : ¬ p true 1 4 := fun t => c133 h _x26 _x25 t _x29 _x33 _x35
  have h3 : ¬ p true 2 4 := fun t => c137 h _x26 _x25 t _x33 _x29 h0
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c9615 h t _x23 h1 h2 h3 _x35 _x33 _x40 _x26 _x29)
  have h6 : ¬ p true 1 6 := fun t => c329 h _x26 _x23 _x33 h5 t h0
  have h7 : ¬ p true 2 6 := fun t => c343 h _x26 _x23 t h5 _x29 h0
  have h8 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 _x28 _x29 h5 t
  exact c9267 h h7 h8 h2 h3 _x25 _x23 h6 h4 _x28 _x35 _x40 _x26 _x29
theorem c9617 (_x18 : p false 3 6) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 1 6 := fun t => c184 h _x2 h1 t _x18 _x16 _x13
  have h4 : ¬ p false 0 6 := fun t => c638 h t _x2 _x13 h2 h0 _x18
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  exact c377 h h6 _x26 _x35 _x33 _x29 h5
theorem c9618 (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c9614 h t _x28 _x14 _x33 _x40 _x26 _x29)
  have h8 : ¬ p true 2 4 := fun t => c137 h _x26 h7 t _x33 _x29 h3
  have h9 : ¬ p true 1 4 := fun t => c133 h _x26 h7 t _x29 _x33 h0
  have h10 : ¬ p true 3 4 := fun t => c141 h _x26 h7 t _x33 _x28 h3
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h14 : ¬ p true 0 2 := fun t => c9616 h t h7 _x28 h0 _x33 _x40 _x26 _x29
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c44 h h15 h2 t h1 h4 h11
  have h17 : ¬ p false 2 3 := fun t => c56 h h15 h2 h12 h4 h1 t
  have h18 : ¬ p false 1 5 := fun t => c64 h h15 h2 t h1 h13 h11
  have h19 : ¬ p false 3 6 := fun t => c9617 h t h15 h13 h11 h0 _x33 _x40 _x26 _x29
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 0 6 := fun t => c371 h t _x26 h3 _x28 _x33 h20
  have h22 : ¬ p true 1 6 := fun t => c9599 h t h21 _x28 h14 h9 h0 h20 h8 _x33 _x40 h5 _x26
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h21)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h25 : ¬ p false 5 6 := fun t => c514 h h23 h2 h12 h13 h1 t
  have h26 : ¬ p false 0 3 := fun t => c544 h t h2 h24 h6 h4 h1
  have h27 : ¬ p false 0 5 := fun t => c616 h h23 t h1 h13 h12 h24
  exact c1680 h h26 h16 h17 h19 h27 h18 _x14 h25
theorem c9619 (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h2 : ¬ p true 1 2 := fun t => c9618 h t _x14 _x33 _x40 _x26 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 2 3 := fun t => c24 h h5 h1 h3 t h0 h4
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c9610 h t _x2 _x25 _x14 _x33 _x40 _x26 _x29)
  have h13 : ¬ p true 0 6 := fun t => c331 h t h11 h7 h8 _x29 h12
  have h14 : ¬ p true 1 6 := fun t => c329 h _x26 h11 _x33 h12 t h8
  have h15 : ¬ p true 2 6 := fun t => c343 h _x26 h11 t h12 _x29 h8
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h19 : ¬ p false 1 3 := fun t => c506 h h16 h1 t h0 h4 h10
  have h20 : ¬ p false 0 3 := fun t => c544 h t h1 h17 h10 h4 h0
  have h21 : ¬ p false 3 6 := fun t => c540 h h5 h1 h17 t h0 h4
  have h22 : ¬ p false 0 5 := fun t => c390 h t h1 h3 h18 h10 h4
  have h23 : ¬ p false 1 5 := fun t => c482 h h16 h5 h4 t h3 h18
  have h24 : ¬ p false 5 6 := fun t => c392 h h5 h1 h3 h18 t h4
  exact c1680 h h20 h19 h6 h21 h22 h23 _x14 h24
theorem c9620 (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9619 h t _x25 _x14 _x33 _x40 _x26 _x29)
  have h6 : ¬ p false 3 6 := fun t => c9612 h t h5 h4 h3 _x33 h2 h1 h0 _x26
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c9618 h t _x14 _x33 _x40 _x26 _x29
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p true 0 6 := fun t => c377 h t _x26 h10 _x33 _x29 _x32
  have h14 : ¬ p false 0 6 := fun t => c9589 h _x32 h9 h5 h7 h4 t _x33 h2 h1 h0 h12 _x26
  exact c6 h h14 h13
theorem c9621 (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c9618 h t _x14 _x33 _x40 _x26 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 2 3 := fun t => c24 h h8 h3 h1 t h2 h5
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c9619 h t _x25 _x14 _x33 _x40 _x26 _x29)
  have h11 : ¬ p false 0 3 := fun t => c4881 h h8 t h3 h10
  have h12 : ¬ p false 3 6 := fun t => c9612 h t h10 h8 h2 _x33 h3 h4 h5 _x26
  have h13 : ¬ p false 1 3 := fun t => c72 h h8 h10 h1 t h2 h5
  have h14 : ¬ p true 1 6 := fun t => c9620 h t _x25 _x14 _x33 _x40 _x26 _x29
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c438 h t h10 h1 h15 h7 h5
  have h17 : ¬ p false 5 6 := fun t => c440 h h8 h10 h1 h15 t h5
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c1680 h h11 h13 h9 h12 h16 t _x14 h17)
  have h19 : ¬ p false 0 6 := fun t => c434 h t h10 h1 h18 h5 h7
  have h20 : ¬ p false 2 6 := fun t => c460 h h8 h10 t h15 h18 h5
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h19 t)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  exact c373 h h21 _x26 h4 _x29 _x33 h22
theorem c9622 (_x23 : p true 0 2) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h1 : ¬ p true 1 2 := fun t => c9618 h t _x14 _x33 _x40 _x26 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c9621 h t _x14 _x33 _x40 _x26 _x29)
  have h7 : ¬ p true 2 4 := fun t => c137 h _x26 h6 t _x33 _x29 h5
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c28 h t h0 h2 h8 h3 h4
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 1 4 := fun t => c133 h _x26 h6 t _x29 _x33 h10
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p true 3 4 := fun t => c99 h h6 _x23 h10 h5 _x29 t
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c9615 h t _x23 h14 h11 h7 h10 _x33 _x40 _x26 _x29)
  have h16 : ¬ p true 0 6 := fun t => c331 h t _x23 h10 h5 _x29 h15
  have h17 : ¬ p true 1 6 := fun t => c329 h _x26 _x23 _x33 h15 t h5
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : ¬ p false 2 3 := fun t => c142 h h19 h0 h2 t h18 h13
  have h22 : ¬ p false 3 6 := fun t => c146 h h19 h0 h2 h8 h18 t
  have h23 : ¬ p false 1 5 := fun t => c526 h h19 h0 t h4 h18 h13
  have h24 : ¬ p false 0 5 := fun t => c542 h t h0 h20 h13 h18 h4
  have h25 : ¬ p false 5 6 := fun t => c754 h h20 h2 h8 h18 h4 t
  have h26 : ¬ p false 1 3 := fun t => c506 h h19 h0 t h4 h3 h13
  exact c1680 h h9 h26 h21 h22 h24 h23 _x14 h25
theorem c9623 (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c9621 h t _x14 _x33 _x40 _x26 _x29)
  have h5 : ¬ p true 2 4 := fun t => c137 h _x26 h4 t _x33 _x29 h3
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c9622 h t _x14 _x33 _x40 _x26 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c44 h h8 h0 t h1 h2 h6
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 1 4 := fun t => c133 h _x26 h4 t _x29 _x33 h10
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c56 h h8 h0 h12 h2 h1 t
  have h14 : ¬ p true 1 2 := fun t => c9618 h t _x14 _x33 _x40 _x26 _x29
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c28 h t h0 h15 h6 h2 h1
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p true 0 6 := fun t => c377 h t _x26 h10 _x33 _x29 _x32
  have h21 : ¬ p true 2 6 := fun t => c361 h _x26 h17 _x33 t _x32 h3
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h24 : ¬ p false 3 6 := fun t => c638 h h22 h8 h6 h2 h1 t
  have h25 : ¬ p false 1 5 := fun t => c434 h h22 h8 h15 t h2 h19
  have h26 : ¬ p false 5 6 := fun t => c382 h h22 h0 h15 h6 h2 t
  have h27 : ¬ p false 0 5 := fun t => c390 h t h0 h15 h23 h19 h2
  exact c1680 h h16 h9 h13 h24 h27 h25 _x14 h26
theorem c9624 (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 1 2 := fun t => c9618 h t _x14 _x33 _x40 _x26 _x29
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c9621 h t _x14 _x33 _x40 _x26 _x29)
  have h10 : ¬ p true 2 4 := fun t => c137 h _x26 h9 t _x33 _x29 h2
  have h11 : ¬ p true 1 4 := fun t => c133 h _x26 h9 t _x29 _x33 h6
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : ¬ p false 0 3 := fun t => c28 h t h1 h8 h12 h3 h0
  have h15 : ¬ p true 0 2 := fun t => c9622 h t _x14 _x33 _x40 _x26 _x29
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c56 h h16 h1 h13 h3 h0 t
  have h18 : ¬ p false 1 3 := fun t => c44 h h16 h1 t h0 h3 h12
  have h19 : ¬ p true 1 6 := fun t => c9623 h t _x14 _x33 _x40 _x26 _x29
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c438 h t h16 h8 h20 h5 h3
  have h22 : ¬ p false 3 6 := fun t => c758 h h20 h8 h12 h3 h0 t
  have h23 : ¬ p false 5 6 := fun t => c428 h h16 h1 h20 t h3 h12
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1680 h h14 h18 h17 h22 h21 t _x14 h23)
  have h25 : ¬ p false 0 6 := fun t => c434 h t h16 h8 h24 h3 h5
  have h26 : ¬ p false 2 6 := fun t => c412 h h16 h1 h24 h3 h5 t
  have h27 : p true 0 6 := Classical.byContradiction (fun t => c6 h h25 t)
  have h28 : p true 2 6 := Classical.byContradiction (fun t => c15 h h26 t)
  exact c373 h h27 _x26 h2 _x29 _x33 h28
theorem c9625 (_x32 : p true 1 6) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9624 h t _x33 _x40 _x26 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c329 h _x26 h0 _x33 t _x32 h4
  have h9 : ¬ p true 5 6 := fun t => c325 h _x26 h0 _x33 _x29 _x32 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : ¬ p false 1 5 := fun t => c528 h _x4 h3 t h2 h10 h7
  have h13 : ¬ p false 1 6 := fun t => c540 h _x4 h3 t h10 h2 h5
  have h14 : ¬ p false 1 2 := fun t => c388 h _x4 h3 t h1 h11 h7
  have h15 : ¬ p false 1 3 := fun t => c508 h _x4 h3 t h2 h11 h7
  have h16 : ¬ p false 2 6 := fun t => c9410 h t h14 h10 _x32 h2 _x2 _x4 h1 _x40 _x26 _x29
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 0 6 := fun t => c373 h t _x26 h4 _x29 _x33 h17
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c710 h h19 _x4 t h1 h2 h10
  have h21 : ¬ p false 1 4 := fun t => c518 h h19 h3 t h5 h2 h10
  have h22 : ¬ p false 2 3 := fun t => c722 h h19 _x4 h5 h1 t h10
  exact c1165 h h15 h21 h12 h13 _x2 h22 h20 h16
theorem c9626 (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9624 h t _x33 _x40 _x26 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 1 6 := fun t => c9625 h t _x4 _x2 _x33 _x40 _x26 _x29
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c420 h _x4 h3 h7 t h1 h5
  have h9 : ¬ p false 3 6 := fun t => c540 h _x4 h3 h7 t h2 h5
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  exact c343 h _x26 h0 h10 h11 _x29 h4
theorem c9627 (_x6 : p false 0 6) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p false 1 3 := fun t => c506 h _x6 _x1 t _x17 _x19 _x20
  have h2 : ¬ p false 1 2 := fun t => c266 h _x6 _x1 t _x14 _x17 _x18
  have h3 : ¬ p false 1 4 := fun t => c518 h _x6 _x1 t _x19 _x17 _x18
  have h4 : ¬ p false 0 3 := fun t => c690 h _x6 t _x17 _x14 _x13 _x20
  have h5 : ¬ p false 1 5 := fun t => c406 h _x6 _x1 t _x14 _x13 _x20
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c886 h _x2 h4 _x4 t h2 h1 h3 h5)
  have h8 : ¬ p true 3 4 := fun t => c141 h _x26 h0 t _x33 h6 _x31
  have h9 : ¬ p false 3 4 := fun t => c732 h _x6 h7 _x14 _x13 t _x18
  exact c16 h h9 h8
theorem c9628 (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9627 h t _x18 _x13 _x4 _x2 _x14 _x17 _x33 _x1 _x31 _x19 _x20 _x26
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c141 h _x26 h1 t _x33 h2 _x31
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c9473 h t _x21 h0 h4 _x13 _x4 _x18 _x15 _x7 _x17 _x2 _x14 _x19 _x20)
  have h6 : ¬ p false 0 3 := fun t => c544 h t _x1 h5 _x20 _x19 _x17
  have h7 : ¬ p false 0 5 := fun t => c422 h t _x1 h5 _x20 _x13 _x14
  have h8 : ¬ p false 1 3 := fun t => c810 h h5 t _x17 _x14 _x13 _x20
  have h9 : ¬ p false 1 5 := fun t => c852 h h5 t _x14 _x13 h4 _x18
  have h10 : ¬ p false 1 4 := fun t => c830 h h5 t _x13 _x14 _x17 _x18
  exact c866 h h6 _x4 h7 h0 _x7 h8 h10 h9
theorem c9629 (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p false 0 4 := fun t => c9626 h t _x2 _x33 _x40 _x26 _x29
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c137 h _x26 h2 t _x33 _x29 h0
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c9624 h t _x33 _x40 _x26 _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 3 6 := fun t => c329 h _x26 h5 _x33 t _x32 h0
  have h13 : ¬ p true 5 6 := fun t => c325 h _x26 h5 _x33 _x29 _x32 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : ¬ p false 0 6 := fun t => c9627 h t h14 h4 h1 _x2 h6 h7 _x33 h8 h0 h9 h11 _x26
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c373 h h17 _x26 h0 _x29 _x33 t
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c9628 h t h19 h15 h14 h4 h1 _x2 h6 h7 _x33 h8 h0 h9 h11 _x26)
  have h21 : ¬ p false 1 3 := fun t => c772 h t h20 h6 h9 h11 h14
  have h22 : ¬ p false 1 6 := fun t => c758 h t h20 h4 h9 h7 h14
  exact c9513 h h22 h4 _x33 h1 h16 h21 h20 h7 _x2 h6 h0 h11 _x26
theorem c9630 (_x18 : p false 3 6) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c810 h _x11 t _x17 _x14 _x13 _x20
  have h1 : ¬ p false 0 5 := fun t => c422 h t _x1 _x11 _x20 _x13 _x14
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p false 0 6 := fun t => c9627 h t _x18 _x13 _x4 _x2 _x14 _x17 _x33 _x1 _x31 _x19 _x20 _x26
  have h4 : ¬ p false 1 2 := fun t => c758 h _x11 t _x13 _x19 _x17 _x18
  have h5 : ¬ p false 1 4 := fun t => c830 h _x11 t _x13 _x14 _x17 _x18
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c871 h _x2 _x4 h1 h3 h4 h0 h5 t)
  have h8 : ¬ p true 3 4 := fun t => c141 h _x26 h2 t _x33 h6 _x31
  have h9 : ¬ p false 3 4 := fun t => c852 h _x11 h7 _x14 _x13 t _x18
  exact c16 h h9 h8
theorem c9631 (_x6 : p false 0 6) (_x15 : p false 2 6) (_x8 : ¬ p false 1 3) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 2 := fun t => c386 h _x6 _x1 t _x14 _x19 _x20
  have h1 : ¬ p false 1 5 := fun t => c406 h _x6 _x1 t _x14 _x13 _x20
  have h2 : ¬ p false 1 4 := fun t => c398 h _x6 _x1 t _x19 _x14 _x15
  exact c886 h _x2 _x3 _x4 _x5 h0 _x8 h2 h1
theorem c9632 (_x2 : ¬ p false 0 2) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9624 h t _x33 _x40 _x26 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p false 0 4 := fun t => c9626 h t _x2 _x33 _x40 _x26 _x29
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c137 h _x26 h9 t _x33 _x29 h3
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p true 1 6 := fun t => c9629 h t _x2 _x33 _x40 _x26 _x29
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c544 h t h2 h13 h6 h4 h1
  have h15 : ¬ p false 0 5 := fun t => c422 h t h2 h13 h6 h11 h0
  have h16 : ¬ p false 1 3 := fun t => c810 h h13 t h1 h0 h11 h6
  have h17 : ¬ p false 3 6 := fun t => c9630 h t h13 h11 h8 _x2 h0 h1 _x33 h2 h3 h4 h6 _x26
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c343 h _x26 h7 t h18 _x29 h3
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 0 6 := fun t => c9631 h t h20 h16 h15 h14 h11 h8 _x2 h0 h2 h4 h6
  have h22 : p true 0 6 := Classical.byContradiction (fun t => c6 h h21 t)
  have h23 : ¬ p true 5 6 := fun t => c323 h h22 h7 _x33 _x29 h3 t
  have h24 : ¬ p true 1 2 := fun t => c371 h h22 _x26 h3 t _x33 h18
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h26 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h24)
  have h27 : ¬ p false 3 4 := fun t => c754 h h13 h26 h11 t h1 h25
  have h28 : ¬ p false 2 3 := fun t => c746 h h13 h26 t h1 h4 h6
  exact c965 h _x2 h8 h15 h21 h16 h28 h27 h17
theorem c9633 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t _x20 _x19 _x14
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c361 h _x26 h3 _x33 t h1 _x31
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c412 h _x2 _x1 t _x19 _x20 h5
  have h7 : ¬ p false 3 6 := fun t => c9612 h t _x2 _x4 _x17 _x33 _x1 _x31 _x19 _x26
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c646 h _x6 _x2 _x14 _x17 t _x20
  have h10 : ¬ p false 1 2 := fun t => c9589 h h1 t _x2 h8 _x4 _x6 _x33 _x1 _x31 _x19 _x20 _x26
  have h11 : ¬ p false 1 4 := fun t => c398 h _x6 _x1 t _x19 _x14 h5
  exact c7023 h _x19 _x2 h2 h6 _x14 h9 _x20 _x1 h7 h10 _x17 h11 _x6
theorem c9634 (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9624 h t _x33 _x40 _x26 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9632 h t _x33 _x40 _x26 _x29)
  have h6 : ¬ p false 1 6 := fun t => c424 h h5 h3 t h1 h4 h2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 3 6 := fun t => c9612 h t h5 h10 h8 _x33 h3 h9 h4 _x26
  have h12 : ¬ p false 0 3 := fun t => c4881 h h10 t h3 h5
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p true 0 2 := fun t => c329 h _x26 t _x33 h13 h7 h9
  have h16 : ¬ p true 2 6 := fun t => c361 h _x26 h14 _x33 t h7 h9
  have h17 : ¬ p false 0 6 := fun t => c9633 h t h10 h5 h2 h8 _x33 h3 h9 h4 h1 _x26
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c377 h h18 _x26 t _x33 _x29 h7
  exact c9455 h h15 h16 _x26 h18 h13 h19 _x25 h9 _x40 h0
theorem c9635 (_x18 : p false 3 6) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9632 h t _x33 _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c9634 h t _x33 _x40 _x26 _x29)
  have h6 : ¬ p true 2 4 := fun t => c137 h _x26 h5 t _x33 _x29 h4
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c44 h h3 h0 t h1 h2 h7
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c9624 h t _x33 _x40 _x26 _x29)
  have h12 : ¬ p false 1 6 := fun t => c424 h h3 h0 t h10 h2 h11
  have h13 : ¬ p false 0 4 := fun t => c648 h t h3 h11 h1 _x18 h10
  have h14 : ¬ p false 0 6 := fun t => c638 h t h3 h7 h2 h1 _x18
  have h15 : ¬ p false 0 5 := fun t => c642 h t h3 h7 h10 _x18 h1
  have h16 : ¬ p false 0 3 := fun t => c652 h t h3 h11 h2 h10 _x18
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h18 : ¬ p false 1 2 := fun t => c9556 h _x18 h8 h16 h7 h1 h14 t h3 h11 h2 h10
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c865 h h16 h13 h15 h14 h18 h8 t h12)
  have h20 : ¬ p false 2 6 := fun t => c9527 h h19 h12 h13 h15 h16 _x18 t h7 h1 h14 h18 h11 h10
  have h21 : ¬ p true 2 6 := fun t => c373 h h17 _x26 h4 _x29 _x33 t
  exact c15 h h20 h21
theorem c9636 (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c9607 h t _x33 _x40 _x26 _x29)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c9624 h t _x33 _x40 _x26 _x29)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9632 h t _x33 _x40 _x26 _x29)
  have h8 : ¬ p false 1 6 := fun t => c424 h h7 h0 t h4 h2 h6
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c9634 h t _x33 _x40 _x26 _x29)
  have h11 : ¬ p true 2 4 := fun t => c137 h _x26 h10 t _x33 _x29 h1
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c44 h h7 h0 t h5 h2 h12
  have h14 : ¬ p false 3 6 := fun t => c9635 h t _x33 _x40 _x26 _x29
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c601 h _x26 h10 t h15 h9 h1
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 0 6 := fun t => c646 h t h7 h6 h5 h17 h4
  have h19 : ¬ p false 1 4 := fun t => c52 h h7 h0 t h17 h5 h6
  have h20 : ¬ p false 1 5 := fun t => c64 h h7 h0 t h5 h17 h12
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h23 : ¬ p true 2 6 := fun t => c373 h h21 _x26 h1 _x29 _x33 t
  have h24 : ¬ p true 1 2 := fun t => c371 h h21 _x26 h1 t _x33 h15
  have h25 : ¬ p true 5 6 := fun t => c589 h _x26 h10 h22 _x29 h15 t
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h27 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h24)
  have h28 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h25)
  have h29 : ¬ p false 0 5 := fun t => c662 h t h7 h26 h4 h17 h5
  have h30 : ¬ p false 0 4 := fun t => c30 h t h0 h27 h6 h5 h17
  exact c5630 h h29 h18 h19 h20 h13 h8 h28 h30 h17 h2 h26
theorem c9637 (_x18 : p false 3 6) (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h2 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c176 h h4 h6 t h9 _x18 h1
  have h11 : ¬ p true 1 2 := fun t => c7932 h t _x29 h10 _x17
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h10 _x17)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h14 : ¬ p false 3 4 := fun t => c146 h h5 h6 h13 h12 t _x18
  have h15 : ¬ p false 0 4 := fun t => c144 h t h6 h13 h1 _x18 h9
  have h16 : ¬ p false 5 6 := fun t => c382 h h5 h6 h13 h12 h7 t
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  exact c597 h _x26 h18 h17 _x29 _x32 h19
theorem c9638 (_x4 : p false 0 4) (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c9637 h t _x32 _x17 _x40 _x26 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 2 := fun t => c5792 h h3 _x29 h4 t
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p true 1 2 := fun t => c9586 h t h6 h1 _x4 _x17 _x40 _x26 _x29
  have h14 : ¬ p false 0 3 := fun t => c4881 h _x4 t h9 h6
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : ¬ p false 3 4 := fun t => c142 h h7 h9 h15 h3 t h12
  have h18 : ¬ p false 1 5 := fun t => c434 h h7 h6 h15 t h10 h12
  have h19 : ¬ p true 2 6 := fun t => c353 h _x26 h16 _x29 _x32 t h8
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 5 6 := fun t => c392 h _x4 h9 h15 h20 t h10
  have h22 : ¬ p false 0 5 := fun t => c390 h t h9 h15 h20 h12 h10
  exact c9591 h h20 h22 h21 h17 h18 _x14 h15 h6 _x4 h9 h10 h12
theorem c9639 (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h2 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c9637 h t _x32 _x17 _x40 _x26 _x29
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p false 0 4 := fun t => c9638 h t _x32 _x17 _x14 _x40 _x26 _x29
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c601 h _x26 h15 t h13 _x32 h8
  have h17 : ¬ p true 1 4 := fun t => c593 h _x26 h15 t _x32 h13 h2
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : ¬ p false 5 6 := fun t => c622 h h5 h4 h1 h18 h9 t
  have h21 : ¬ p false 1 2 := fun t => c142 h h5 h7 t h1 h18 h11
  have h22 : ¬ p false 2 6 := fun t => c170 h h5 h7 h19 h18 h1 t
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h24 : p true 1 2 := Classical.byContradiction (fun t => c7 h h21 t)
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h26 : ¬ p true 2 4 := fun t => c477 h _x26 h15 t h24 _x32 h23
  exact c3577 h _x40 h13 h24 h8 h10 h16 _x32 _x29 h23 h2 h26 h25 h6
theorem c9640 (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x17 : ¬ p false 3 5) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 0 2 := fun t => c5792 h h2 _x29 h3 t
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p false 1 4 := fun t => c176 h h5 h7 t h11 h12 h2
  have h14 : ¬ p true 1 2 := fun t => c9238 h h2 h0 _x17 h12 t h6 _x35 _x26 _x29
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h13 _x17)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h18 : ¬ p false 5 6 := fun t => c382 h h6 h7 h17 h16 h9 t
  have h19 : ¬ p false 0 3 := fun t => c186 h t h7 h0 h11 h16 h2
  have h20 : ¬ p false 0 4 := fun t => c182 h t h7 h0 h12 h2 h16
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h24 : ¬ p true 0 6 := fun t => c587 h t h23 h15 _x29 h3 h21
  have h25 : ¬ p true 2 4 := fun t => c113 h h23 h22 _x29 h8 _x35 t
  exact c1611 h h4 h14 h1 h25 h24 _x32 _x39 h10
theorem c9641 (_x4 : p false 0 4) (_x39 : p true 3 6) (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 2 := fun t => c5792 h h3 _x29 h4 t
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h8 : ¬ p false 3 4 := fun t => c188 h h6 h7 _x11 h1 t h3
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p true 1 2 := fun t => c9586 h t h6 _x39 _x4 _x17 _x40 _x26 _x29
  have h12 : ¬ p false 0 3 := fun t => c4881 h _x4 t h7 h6
  have h13 : ¬ p false 1 3 := fun t => c204 h _x4 h6 h3 t _x11 h1
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h15 : ¬ p false 3 6 := fun t => c144 h _x4 h7 h14 h3 t h1
  have h16 : ¬ p false 1 5 := fun t => c434 h h9 h6 h14 t h10 h1
  have h17 : ¬ p false 0 5 := fun t => c438 h t h6 h14 _x11 h1 h10
  have h18 : ¬ p false 5 6 := fun t => c440 h _x4 h6 h14 _x11 t h10
  exact c5475 h h17 h16 h18 h13 h8 h12 h9 h15 h1 h7 h14
theorem c9642 (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : ¬ p true 5 6 := fun t => c589 h _x26 _x25 h3 _x29 _x39 t
  have h6 : ¬ p false 5 6 := fun t => c382 h h0 h1 _x7 h4 h2 t
  exact c21 h h6 h5
theorem c9643 (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : ¬ p true 0 2 := fun t => c5792 h h2 _x29 h7 t
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p true 1 6 := fun t => c9639 h t _x17 _x14 _x40 _x26 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c188 h h10 h3 h12 h6 t h2
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c9640 h t h11 _x17 h0 _x40 _x26 _x29)
  have h16 : ¬ p false 0 4 := fun t => c9641 h t h15 h12 _x17 _x40 _x26 _x29
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c139 h _x26 h17 h14 _x29 t h0
  have h19 : ¬ p true 2 6 := fun t => c721 h _x26 h17 h14 h15 t h0
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : ¬ p false 1 5 := fun t => c434 h h8 h10 h20 t h4 h6
  have h23 : ¬ p false 0 5 := fun t => c438 h t h10 h20 h12 h6 h4
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9642 h t h20 h17 h15 _x17 _x40 _x26 _x29)
  have h25 : ¬ p false 5 6 := fun t => c430 h h8 h10 h20 h24 h4 t
  have h26 : ¬ p false 3 6 := fun t => c176 h h10 h3 h24 h6 t h2
  have h27 : ¬ p false 0 3 := fun t => c174 h t h3 h24 h6 h21 h2
  have h28 : ¬ p false 1 3 := fun t => c202 h h8 h10 h2 t h24 h6
  exact c5475 h h23 h22 h25 h28 h13 h27 h8 h26 h6 h3 h20
theorem c9644 (_x25 : ¬ p true 0 4) (_x6 : p false 0 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9643 h t _x14 _x40 _x26 _x29)
  have h4 : ¬ p false 1 4 := fun t => c518 h _x6 h1 t h0 h3 h2
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c506 h _x6 h1 t h3 h0 h7
  have h9 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : ¬ p true 3 5 := fun t => c5792 h h10 _x29 t h11
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h15 : ¬ p false 2 6 := fun t => c724 h _x6 h14 h0 h3 h10 t
  have h16 : ¬ p false 1 6 := fun t => c540 h h14 h1 t h2 h3 h0
  have h17 : ¬ p false 1 5 := fun t => c528 h h14 h1 t h3 h2 h7
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c1163 h h8 h4 h17 h16 _x2 t _x14 h15)
  have h20 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 h18 h13
  have h21 : ¬ p false 5 6 := fun t => c706 h _x6 h14 h19 h10 h3 t
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c1643 h h20 h9 h12 _x39 _x25 t _x40 h6)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  exact c445 h _x26 h11 h22 h5 _x32 h23
theorem c9645 (_x6 : p false 0 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 3 5 := fun t => c5792 h h2 _x29 t h3
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c9643 h t _x14 _x40 _x26 _x29)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c506 h _x6 h7 t h5 h9 h11
  have h13 : ¬ p false 1 4 := fun t => c518 h _x6 h7 t h9 h5 h0
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c9644 h t _x6 _x39 _x32 _x2 _x14 _x40 _x26 _x29)
  have h16 : ¬ p true 3 4 := fun t => c99 h h15 h3 h6 h8 _x29 t
  have h17 : ¬ p true 2 6 := fun t => c473 h _x26 h15 h14 _x32 t h6
  have h18 : ¬ p true 5 6 := fun t => c457 h h15 h3 h6 t _x32 h14
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h21 : ¬ p false 1 5 := fun t => c526 h _x6 h7 t h5 h19 h11
  have h22 : ¬ p false 1 2 := fun t => c142 h _x6 h7 t h2 h19 h11
  have h23 : ¬ p false 0 5 := fun t => c9475 h t _x6 h2 h20 h5 h3 _x40 _x26 _x29
  have h24 : ¬ p false 0 4 := fun t => c724 h _x6 t h9 h5 h2 h20
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c886 h _x2 t h24 h23 h22 h12 h13 h21)
  have h26 : ¬ p false 2 4 := fun t => c694 h _x6 h25 h5 h9 t h20
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c13 h h26 t)
  have h28 : ¬ p true 0 3 := fun t => c113 h h15 t _x29 h8 h6 h27
  have h29 : ¬ p true 0 6 := fun t => c479 h t h15 h27 h6 h8 _x32
  exact c1743 h h28 h1 h16 h4 h29 h17 h10 h18
theorem c9646 (_x15 : p false 2 6) (_x4 : p false 0 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9643 h t _x14 _x40 _x26 _x29)
  have h5 : ¬ p false 1 5 := fun t => c528 h _x4 h0 t h4 h3 h2
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 1 6 := fun t => c540 h _x4 h0 t h3 h4 h6
  have h8 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 1 2 := fun t => c24 h _x4 h0 t h9 h4 h6
  have h11 : ¬ p false 0 6 := fun t => c9645 h t _x39 _x32 _x2 _x14 _x40 _x26 _x29
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : ¬ p false 1 3 := fun t => c156 h _x4 h0 t h9 _x15 h2
  have h16 : ¬ p false 0 5 := fun t => c726 h t _x4 h2 _x15 h9 h4
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c874 h _x2 t h16 h11 h10 h15 h5 h7)
  have h18 : ¬ p false 1 4 := fun t => c174 h h17 h0 t h2 _x15 h9
  have h19 : ¬ p false 5 6 := fun t => c680 h _x4 h17 h9 _x15 t h6
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : ¬ p true 2 4 := fun t => c497 h h12 _x26 h14 t h20 _x32
  exact c8960 h h14 h20 h8 h21 h22 _x39 _x32 h13 _x40 h1 _x29
theorem c9647 (_x25 : ¬ p true 0 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9645 h t _x39 _x32 _x2 _x14 _x40 _x26 _x29
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 3 5 := fun t => c5792 h h3 _x29 t h4
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 2 6 := fun t => c9646 h t h9 _x39 _x32 _x2 _x14 _x40 _x26 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c8939 h h6 h1 t h5 h11 _x39 _x32 _x40 _x26 _x29
  exact c6831 h h7 _x40 h8 _x39 _x26 h6 _x25 h11 h5 h12 h1 _x29
theorem c9648 (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9643 h t _x14 _x40 _x26 _x29)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : ¬ p false 0 6 := fun t => c9645 h t _x39 _x32 _x2 _x14 _x40 _x26 _x29
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c9647 h t _x39 _x32 _x2 _x14 _x40 _x26 _x29)
  have h14 : ¬ p true 3 4 := fun t => c99 h h13 h2 h5 h6 _x29 t
  have h15 : ¬ p true 2 6 := fun t => c9355 h t _x39 h3 _x32 h13 h12 h5 _x40 _x26 _x29
  have h16 : ¬ p true 2 4 := fun t => c479 h h12 h13 t h5 h6 _x32
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h20 : ¬ p false 5 6 := fun t => c9356 h h18 t h9 h10 h17 _x2 h19 h1 h4 h11 h7
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 0 3 := fun t => c337 h t h2 h5 h21 _x32 _x29
  have h23 : ¬ p true 1 4 := fun t => c457 h h13 h2 h5 h21 _x32 t
  exact c1642 h h22 h0 h3 _x39 h23 h16 _x40 h8
theorem c9649 (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9643 h t _x14 _x40 _x26 _x29)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c9648 h t _x32 _x2 _x14 _x40 _x26 _x29)
  have h12 : ¬ p true 2 6 := fun t => c343 h _x26 h2 t h11 _x29 h7
  have h13 : ¬ p true 0 3 := fun t => c333 h t h2 h5 h7 _x32 h11
  have h14 : ¬ p true 0 6 := fun t => c331 h t h2 h5 h7 _x29 h11
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h18 : ¬ p false 0 4 := fun t => c724 h h17 t h8 h4 h1 h15
  have h19 : ¬ p false 2 4 := fun t => c4879 h h4 h11 h5 h15 t h8 _x29 _x26 h16 h6
  have h20 : ¬ p false 1 4 := fun t => c174 h h16 h6 t h10 h15 h1
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h24 : ¬ p true 3 4 := fun t => c99 h h21 h2 h5 h7 _x29 t
  have h25 : ¬ p true 5 6 := fun t => c445 h _x26 h2 h22 h23 _x32 t
  exact c1743 h h13 h0 h24 h3 h14 h12 h9 h25
theorem c9650 (_x6 : p false 0 6) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c540 h t _x1 _x11 _x18 _x17 _x19
  have h1 : ¬ p false 1 2 := fun t => c746 h _x11 t _x12 _x17 _x19 _x20
  have h2 : ¬ p false 0 3 := fun t => c544 h t _x1 _x11 _x20 _x19 _x17
  have h3 : ¬ p false 1 3 := fun t => c506 h _x6 _x1 t _x17 _x19 _x20
  have h4 : ¬ p false 1 4 := fun t => c518 h _x6 _x1 t _x19 _x17 _x18
  exact c9498 h _x13 h3 h4 _x11 h2 _x12 _x6 h0 _x18 h1 _x2 _x19
theorem c9651 (_x18 : p false 3 6) (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 2 := fun t => c746 h _x11 t _x12 _x17 _x19 _x20
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p false 0 3 := fun t => c544 h t _x1 _x11 _x20 _x19 _x17
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p false 0 4 := fun t => c540 h t _x1 _x11 _x18 _x17 _x19
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 3 4 := fun t => c99 h h6 h4 _x35 _x31 _x29 t
  have h8 : ¬ p true 2 4 := fun t => c113 h h6 h3 _x29 _x31 _x35 t
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : ¬ p false 0 6 := fun t => c9650 h t h10 _x18 _x11 _x2 _x17 _x12 _x1 _x19 _x20
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c351 h h12 h3 _x29 _x31 _x35 t
  have h14 : ¬ p true 5 6 := fun t => c347 h h12 h3 _x29 h1 _x35 t
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  exact c9356 h h15 h16 _x20 _x18 h9 _x2 h10 _x12 _x17 h11 _x19
theorem c9652 (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9643 h t _x14 _x40 _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p true 1 6 := fun t => c9649 h t _x2 _x14 _x40 _x26 _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c544 h t h4 h11 h8 h6 h0
  have h13 : ¬ p false 1 2 := fun t => c746 h h11 t h3 h0 h6 h8
  have h14 : ¬ p false 3 6 := fun t => c9651 h t h11 _x2 h0 h1 h3 h4 h5 h6 h8 _x29
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c343 h _x26 h9 t h15 _x29 h5
  have h17 : ¬ p true 0 6 := fun t => c331 h t h9 h1 h5 _x29 h15
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h20 : ¬ p false 1 5 := fun t => c290 h h19 h4 t h0 h3 h18
  have h21 : ¬ p false 0 5 := fun t => c9475 h t h19 h3 h18 h0 h9 _x40 _x26 _x29
  have h22 : ¬ p false 0 4 := fun t => c724 h h19 t h6 h0 h3 h18
  have h23 : ¬ p false 1 4 := fun t => c844 h h11 t h6 h0 h3 h18
  have h24 : ¬ p false 1 3 := fun t => c506 h h19 h4 t h0 h6 h8
  exact c886 h _x2 h12 h22 h21 h13 h24 h23 h20
theorem c9653 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9652 h t _x14 _x40 _x26 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9643 h t _x14 _x40 _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 0 3 := fun t => c4881 h _x4 t h3 h0
  have h6 : ¬ p false 2 6 := fun t => c660 h _x4 h0 t _x18 h1 h4
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  exact c353 h _x26 h7 _x29 _x32 h8 h2
theorem c9654 (_x18 : p false 3 6) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9643 h t _x14 _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9652 h t _x14 _x40 _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c626 h t h3 h7 h1 h2 h5
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p false 1 4 := fun t => c56 h h3 h0 t h2 h1 h7
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : ¬ p true 2 4 := fun t => c497 h h9 _x26 h12 t h11 _x32
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c44 h h3 h0 t h1 h2 h14
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h17 : ¬ p false 0 5 := fun t => c630 h t h3 h7 _x18 h5 h2
  have h18 : ¬ p false 0 4 := fun t => c9653 h t _x18 _x32 _x14 _x40 _x26 _x29
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c471 h h9 h19 h11 h16 h12 t
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h22 : ¬ p false 1 5 := fun t => c292 h h3 h0 t h1 _x18 h21
  have h23 : ¬ p false 0 3 := fun t => c664 h t h3 h21 h5 h2 h1
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c862 h h23 h18 h17 h8 h15 h10 h22 t)
  have h25 : p false 1 2 := Classical.byContradiction (fun t => c866 h h23 h18 h17 h8 t h15 h10 h22)
  exact c746 h h24 h25 h7 h1 h2 h5
theorem c9655 (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h2 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9643 h t _x14 _x40 _x26 _x29)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9652 h t _x14 _x40 _x26 _x29)
  have h6 : ¬ p false 1 4 := fun t => c56 h h5 h1 t h0 h4 h3
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c626 h t h5 h3 h4 h0 h9
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h14 : ¬ p true 2 4 := fun t => c497 h h11 _x26 h12 t h7 _x32
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c44 h h5 h1 t h4 h0 h15
  have h17 : ¬ p false 3 6 := fun t => c9654 h t _x32 _x14 _x40 _x26 _x29
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c375 h h11 _x26 h12 t _x29 h18
  have h20 : ¬ p true 3 4 := fun t => c613 h h11 _x26 h13 h7 t h18
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h23 : ¬ p false 0 4 := fun t => c24 h t h1 h21 h3 h4 h0
  have h24 : ¬ p false 1 6 := fun t => c746 h t h21 h3 h4 h0 h9
  have h25 : ¬ p false 0 5 := fun t => c26 h t h1 h21 h15 h22 h4
  have h26 : ¬ p false 0 3 := fun t => c28 h t h1 h21 h15 h0 h4
  have h27 : ¬ p false 1 5 := fun t => c64 h h5 h1 t h4 h22 h15
  exact c862 h h26 h23 h25 h10 h16 h6 h27 h24
theorem c9656 (_x14 : ¬ p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c9643 h t _x14 _x40 _x26 _x29)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c9652 h t _x14 _x40 _x26 _x29)
  have h9 : ¬ p false 1 4 := fun t => c56 h h8 h2 t h3 h7 h1
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c9655 h t _x14 _x40 _x26 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c544 h t h2 h12 h5 h3 h7
  have h14 : ¬ p false 3 4 := fun t => c188 h h8 h2 h12 h5 t h1
  have h15 : ¬ p false 1 2 := fun t => c746 h h12 t h1 h7 h3 h5
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  exact c123 h _x26 h16 h17 h10 h18 h6
theorem c9657 (_x6 : p false 0 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c506 h _x6 h6 t h4 h8 h10
  have h12 : ¬ p false 1 2 := fun t => c386 h _x6 h6 t h5 h8 h10
  have h13 : ¬ p false 1 4 := fun t => c518 h _x6 h6 t h8 h4 _x18
  have h14 : ¬ p false 1 5 := fun t => c286 h _x6 h6 t h5 h1 _x18
  have h15 : ¬ p false 0 3 := fun t => c674 h _x6 t h1 h5 h8 h10
  have h16 : ¬ p false 0 4 := fun t => c722 h _x6 t h8 h5 h1 _x18
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c886 h _x2 h15 h16 t h12 h11 h13 h14)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : ¬ p false 2 4 := fun t => c734 h _x6 h17 h4 h1 t h10
  have h20 : ¬ p false 2 6 := fun t => c9475 h h17 _x6 h1 t h4 h2 _x40 _x26 _x29
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  exact c481 h _x26 h18 h21 h22 _x32 h7
theorem c9658 (_x25 : ¬ p true 0 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p false 0 6 := fun t => c9657 h t h0 _x32 _x2 _x40 _x26 _x29
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 3 5 := fun t => c5792 h h4 _x29 t h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h15 : ¬ p false 1 2 := fun t => c24 h h14 h9 t h4 h7 h11
  have h16 : ¬ p false 1 6 := fun t => c540 h h14 h9 t h0 h7 h11
  have h17 : ¬ p false 0 5 := fun t => c728 h t h14 h13 h0 h4 h8
  have h18 : ¬ p false 1 5 := fun t => c528 h h14 h9 t h7 h0 h13
  have h19 : ¬ p false 1 3 := fun t => c36 h h14 h9 t h4 h8 h11
  have h20 : ¬ p false 2 6 := fun t => c9410 h t h15 h0 _x32 h7 _x2 h14 h8 _x40 _x26 _x29
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c874 h _x2 t h17 h1 h15 h19 h18 h16)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h23 : ¬ p false 1 4 := fun t => c54 h h21 h9 t h11 h8 h4
  have h24 : ¬ p false 5 6 := fun t => c676 h h14 h21 h4 h8 t h13
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h27 : ¬ p true 2 4 := fun t => c493 h h2 _x26 h10 h25 t h22
  have h28 : ¬ p true 0 3 := fun t => c345 h t h5 h22 h26 h10 _x29
  exact c1643 h h28 h3 h6 _x39 _x25 h27 _x40 h12
theorem c9659 (_x4 : p false 0 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c9658 h t _x39 _x32 _x2 _x40 _x26 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p false 0 6 := fun t => c9657 h t h1 _x32 _x2 _x40 _x26 _x29
  have h3 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 3 5 := fun t => c5792 h h4 _x29 t h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 1 2 := fun t => c24 h _x4 h9 t h4 h7 h11
  have h15 : ¬ p false 1 6 := fun t => c540 h _x4 h9 t h1 h7 h11
  have h16 : ¬ p false 0 5 := fun t => c728 h t _x4 h13 h1 h4 h8
  have h17 : ¬ p false 1 5 := fun t => c528 h _x4 h9 t h7 h1 h13
  have h18 : ¬ p false 1 3 := fun t => c36 h _x4 h9 t h4 h8 h11
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h20 : ¬ p false 2 6 := fun t => c9410 h t h14 h1 _x32 h7 _x2 _x4 h8 _x40 _x26 _x29
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c874 h _x2 t h16 h2 h14 h18 h17 h15)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h23 : ¬ p false 5 6 := fun t => c676 h _x4 h21 h4 h8 t h13
  have h24 : ¬ p true 2 4 := fun t => c481 h _x26 h0 t h22 _x32 h10
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  exact c9501 h h25 h24 h3 h22 h6 h19 h5 h0 _x40 _x26 _x29
theorem c9660 (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c9480 h t _x6 h1 _x4 _x18 _x15 _x7 h4 _x2 _x25 h5 h7 _x26 _x29)
  have h11 : ¬ p false 0 3 := fun t => c300 h t h6 h10 _x15 h5 h4
  have h12 : ¬ p false 1 5 := fun t => c9481 h t h10 h1 _x18 _x15 h2 _x40 _x26 _x29
  have h13 : ¬ p false 1 4 := fun t => c844 h h10 t h7 h4 h1 _x15
  have h14 : ¬ p false 1 3 := fun t => c794 h h10 t h1 h5 h7 h9
  exact c881 h _x2 h11 _x4 _x6 _x7 h14 h13 h12
theorem c9661 (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c9500 h _x3 _x13 t _x12 _x6 _x4 _x18 _x36 _x7 _x2 _x14 _x31 _x20 _x29)
  exact c5093 h h0 _x4 _x2 _x18 _x20 _x6 _x13 _x3 _x14 _x16 _x19 _x7 _x12
theorem c9662 (_x7 : ¬ p false 1 2) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c9659 h t _x39 _x32 _x2 _x40 _x26 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c9658 h t _x39 _x32 _x2 _x40 _x26 _x29)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p false 0 6 := fun t => c9657 h t h2 _x32 _x2 _x40 _x26 _x29
  have h4 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p true 3 5 := fun t => c5792 h h5 _x29 t h6
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : ¬ p false 2 6 := fun t => c9660 h t _x7 h0 h1 h3 h2 _x2 _x40 _x26 _x29
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c219 h h1 h6 h17 _x32 _x29 t
  have h19 : ¬ p true 2 4 := fun t => c481 h _x26 h1 t h17 _x32 h11
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h22 : ¬ p true 5 6 := fun t => c9501 h t h19 h4 h17 h7 h15 h6 h1 _x40 _x26 _x29
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c9661 h t h21 h20 h17 _x7 h0 h3 h2 _x2 h9 h5 h11 h12 h14 _x29)
  have h25 : ¬ p false 1 6 := fun t => c544 h h24 h10 t h14 h12 h8
  have h26 : ¬ p false 0 5 := fun t => c702 h t h24 h2 h14 h21 h9
  exact c9503 h h23 h26 h14 h21 h25 h5 h3 h0 h2 _x7 _x2 h9
theorem c9663 (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : ¬ p false 0 6 := fun t => c9657 h t h10 _x32 _x2 _x40 _x26 _x29
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c9658 h t _x39 _x32 _x2 _x40 _x26 _x29)
  have h13 : ¬ p false 0 4 := fun t => c9659 h t _x39 _x32 _x2 _x40 _x26 _x29
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c9662 h t _x39 _x32 _x2 _x40 _x26 _x29)
  have h15 : ¬ p false 1 3 := fun t => c772 h t h14 h5 h7 h9 h10
  have h16 : ¬ p false 2 6 := fun t => c9515 h h10 h1 h13 h11 t h14 h4 _x2 h5 h7 h9
  have h17 : ¬ p false 1 6 := fun t => c746 h t h14 h1 h4 h7 h9
  have h18 : ¬ p false 1 5 := fun t => c750 h t h14 h1 h10 h9 h7
  have h19 : ¬ p false 1 4 := fun t => c768 h t h14 h5 h4 h10 h9
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c867 h _x2 h13 t h11 h15 h19 h18 h17)
  have h22 : ¬ p true 3 4 := fun t => c219 h h12 h2 h20 _x32 _x29 t
  have h23 : ¬ p false 3 4 := fun t => c22 h h21 h6 h14 h1 t h7
  exact c16 h h23 h22
theorem c9664 (_x6 : p false 0 6) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c506 h _x6 h6 t h4 h7 h9
  have h11 : ¬ p false 1 2 := fun t => c386 h _x6 h6 t h5 h7 h9
  have h12 : ¬ p false 0 3 := fun t => c674 h _x6 t h1 h5 h7 h9
  have h13 : ¬ p false 1 5 := fun t => c290 h _x6 h6 t h4 h1 _x15
  have h14 : ¬ p false 0 5 := fun t => c9475 h t _x6 h1 _x15 h4 h2 _x40 _x26 _x29
  have h15 : ¬ p false 1 4 := fun t => c398 h _x6 h6 t h7 h5 _x15
  have h16 : ¬ p false 0 4 := fun t => c724 h _x6 t h7 h4 h1 _x15
  exact c886 h _x2 h12 h16 h14 h11 h10 h15 h13
theorem c9665 (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 2 := fun t => c24 h _x4 _x1 t _x12 _x17 _x19
  have h1 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t _x14 _x15 _x20
  have h2 : ¬ p false 0 5 := fun t => c726 h t _x4 _x20 _x15 _x12 _x17
  have h3 : ¬ p false 1 3 := fun t => c36 h _x4 _x1 t _x12 _x14 _x19
  have h4 : ¬ p false 1 6 := fun t => c420 h _x4 _x1 t _x15 _x14 _x19
  have h5 : ¬ p false 0 3 := fun t => c692 h _x4 t _x17 _x14 _x15 _x20
  exact c874 h _x2 h5 h2 _x6 h0 h3 h1 h4
theorem c9666 (_x7 : ¬ p false 1 2) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h4 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p true 3 5 := fun t => c5792 h h5 _x29 t h7
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c9663 h t _x32 _x2 _x40 _x26 _x29)
  have h12 : ¬ p true 2 6 := fun t => c343 h _x26 h7 t h11 _x29 h10
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c9664 h t h13 _x2 _x40 _x26 _x29
  have h15 : ¬ p false 0 4 := fun t => c9665 h t h14 h13 h9 _x2 h6 h5 h3 h2 h1
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h18 : ¬ p true 2 5 := fun t => c331 h h17 h7 t h10 _x29 h11
  have h19 : ¬ p true 3 4 := fun t => c601 h _x26 h16 t h11 _x32 h10
  have h20 : ¬ p true 5 6 := fun t => c9516 h t h19 h11 h18 h4 h12 h7 h16 _x40 _x26 _x29
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h23 : ¬ p true 2 4 := fun t => c255 h h17 h16 t h22 _x29 h11
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c9489 h t h24 h14 h5 h15 h21 h11 h13 _x7 _x2 h16 h6 h10 h2 h1 _x26)
  have h26 : ¬ p false 0 5 := fun t => c418 h t h3 h25 h13 h24 h2
  have h27 : ¬ p false 0 3 := fun t => c544 h t h3 h25 h1 h2 h9
  exact c9422 h h24 h25 h21 _x7 h26 h14 h27 h5 h9 _x2 h6 h1
theorem c9667 (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c9663 h t _x32 _x2 _x40 _x26 _x29)
  have h12 : ¬ p true 2 6 := fun t => c343 h _x26 h2 t h11 _x29 h7
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c9664 h t h13 _x2 _x40 _x26 _x29
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c331 h h15 h2 t h7 _x29 h11
  have h17 : ¬ p false 0 4 := fun t => c9665 h t h14 h13 h4 _x2 h5 h1 h6 h8 h10
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 3 4 := fun t => c601 h _x26 h18 t h11 _x32 h7
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h21 : ¬ p true 5 6 := fun t => c9516 h t h19 h11 h16 h0 h12 h2 h18 _x40 _x26 _x29
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : p false 1 2 := Classical.byContradiction (fun t => c9666 h t _x32 _x2 _x40 _x26 _x29)
  have h24 : ¬ p false 1 6 := fun t => c746 h t h23 h1 h4 h8 h10
  have h25 : ¬ p false 1 3 := fun t => c784 h t h23 h13 h10 h8 h4
  have h26 : ¬ p false 0 5 := fun t => c390 h t h6 h23 h13 h10 h8
  have h27 : ¬ p false 1 5 := fun t => c782 h t h23 h13 h10 h20 h4
  have h28 : ¬ p false 1 4 := fun t => c786 h t h23 h13 h22 h4 h20
  exact c867 h _x2 h17 h26 h14 h25 h28 h27 h24
theorem c9668 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h1 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 1 6 := fun t => c9667 h t _x2 _x40 _x26 _x29
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c794 h h7 t h2 h0 h3 h5
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p true 3 5 := fun t => c5792 h h2 _x29 t h9
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 1 2 := fun t => c746 h h7 t h2 h11 h3 h5
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h14 : ¬ p false 0 3 := fun t => c544 h t h13 h7 h5 h3 h11
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h16 : ¬ p false 0 4 := fun t => c540 h t h13 h7 _x18 h11 h3
  have h17 : ¬ p false 0 5 := fun t => c302 h t h13 h7 _x18 h2 h0
  have h18 : ¬ p false 1 4 := fun t => c842 h h7 t h3 h0 h2 _x18
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c886 h _x2 h14 h16 h17 h12 h8 h18 t)
  have h20 : ¬ p false 2 4 := fun t => c858 h h7 h19 h3 t h2 _x18
  have h21 : ¬ p false 3 4 := fun t => c850 h h7 h19 h0 h2 t h5
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  exact c95 h _x26 h9 h22 h23 _x29 h15
theorem c9669 (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h1 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 3 5 := fun t => c5792 h h2 _x29 t h8
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p true 1 6 := fun t => c9667 h t _x2 _x40 _x26 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c544 h t h3 h12 h7 h5 h10
  have h14 : ¬ p false 1 2 := fun t => c746 h h12 t h2 h10 h5 h7
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h17 : ¬ p false 3 6 := fun t => c9668 h t _x2 _x40 _x26 _x29
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c343 h _x26 h8 t h18 _x29 h4
  have h20 : ¬ p true 5 6 := fun t => c317 h h15 h8 h16 h4 t h18
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : ¬ p false 0 6 := fun t => c9664 h t h21 _x2 _x40 _x26 _x29
  have h24 : ¬ p false 0 4 := fun t => c420 h t h3 h12 h21 h0 h5
  have h25 : ¬ p false 0 5 := fun t => c298 h t h3 h12 h21 h2 h10
  have h26 : p true 0 6 := Classical.byContradiction (fun t => c6 h h23 t)
  have h27 : ¬ p false 2 4 := fun t => c9422 h t h12 h22 h14 h25 h23 h13 h2 h10 _x2 h0 h7
  have h28 : p true 0 4 := Classical.byContradiction (fun t => c4 h h24 t)
  have h29 : ¬ p true 2 4 := fun t => c255 h h26 h28 t h16 _x29 h18
  exact c13 h h27 h29
theorem c9670 (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9669 h t _x40 _x26 _x29)
  have h6 : ¬ p false 1 6 := fun t => c424 h h5 h3 t h1 h4 h2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c652 h t h5 h2 h4 h1 _x18
  have h11 : ¬ p false 1 4 := fun t => c176 h h5 h3 t h1 _x18 h9
  have h12 : ¬ p false 0 5 := fun t => c630 h t h5 h9 _x18 h1 h4
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c9637 h _x18 h7 t _x40 _x26 _x29)
  have h14 : ¬ p false 0 6 := fun t => c626 h t h5 h9 h13 h4 h1
  have h15 : ¬ p false 0 4 := fun t => c648 h t h5 h2 h13 _x18 h1
  have h16 : ¬ p false 1 2 := fun t => c9559 h _x18 h9 h13 h14 t h5 h2 h4 h1
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c865 h h10 h15 h12 h14 h16 t h11 h6)
  have h18 : ¬ p false 2 6 := fun t => c9530 h t h6 h12 h10 h15 _x18 h9 h14 h16 h2 h4 h1
  have h19 : ¬ p false 2 4 := fun t => c164 h h5 h3 h17 _x18 h1 t
  have h20 : ¬ p false 5 6 := fun t => c284 h h5 h3 h17 _x18 t h2
  have h21 : ¬ p false 3 4 := fun t => c40 h h5 h3 h17 t h4 h2
  exact c1835 h h15 h11 h19 h21 h14 h6 h18 h20
theorem c9671 (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c9670 h t _x40 _x26 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h3 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : ¬ p false 1 2 := fun t => c386 h h10 h5 t h2 h7 h9
  have h12 : ¬ p false 0 3 := fun t => c674 h h10 t h4 h2 h7 h9
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h13 _x29 t _x17)
  have h16 : ¬ p true 2 6 := fun t => c369 h _x26 h14 h1 t h13 h6
  have h17 : ¬ p false 2 6 := fun t => c398 h h10 h5 h15 h7 h2 t
  exact c15 h h17 h16
theorem c9672 (_x4 : p false 0 4) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9669 h t _x40 _x26 _x29)
  have h4 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c9671 h t _x40 _x26 _x29)
  have h7 : ¬ p false 0 6 := fun t => c626 h t h3 h5 h6 h0 h2
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p false 3 6 := fun t => c9670 h t _x40 _x26 _x29
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c375 h h8 _x26 t _x28 _x29 h10
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h13 : ¬ p false 1 4 := fun t => c56 h h3 h12 t h0 h6 h5
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h16 : ¬ p false 0 3 := fun t => c4881 h _x4 t h12 h3
  have h17 : ¬ p false 5 6 := fun t => c628 h _x4 h3 h5 h6 t h2
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : ¬ p true 2 6 := fun t => c369 h _x26 h18 h10 t _x28 h15
  have h21 : ¬ p true 0 4 := fun t => c589 h _x26 t h14 _x29 h10 h19
  have h22 : ¬ p true 0 2 := fun t => c313 h _x26 t _x28 _x29 h10 h19
  exact c9455 h h22 h20 _x26 h8 h10 h11 h21 h15 _x40 h1
theorem c9673 (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c9669 h t _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : ¬ p false 3 6 := fun t => c9670 h t _x40 _x26 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c9671 h t _x40 _x26 _x29)
  have h12 : ¬ p false 0 6 := fun t => c626 h t h2 h10 h11 h3 h8
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p false 1 4 := fun t => c56 h h2 h0 t h3 h11 h10
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c613 h h13 _x26 h4 h15 t h6
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c40 h h2 h0 t h17 h3 h1
  have h19 : ¬ p false 1 6 := fun t => c424 h h2 h0 t h8 h3 h1
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h21 : ¬ p false 0 4 := fun t => c9672 h t h20 _x40 _x26 _x29
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : ¬ p true 5 6 := fun t => c589 h _x26 h22 h15 _x29 h6 t
  have h24 : ¬ p true 2 4 := fun t => c255 h h13 h22 t h20 _x29 h6
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h24)
  have h27 : ¬ p false 0 3 := fun t => c644 h t h2 h26 h8 h25 h11
  have h28 : ¬ p false 0 5 := fun t => c624 h t h2 h10 h17 h8 h25
  exact c5129 h h27 h19 h3 h21 h14 h18 h17 h28 h25 _x7 h10
theorem c9674 (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c9562 h t _x40 _x26 _x29)
  have h5 : ¬ p true 2 3 := fun t => c9636 h t _x40 _x26 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c9656 h t _x40 _x26 _x29)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c9669 h t _x40 _x26 _x29)
  have h9 : ¬ p false 1 6 := fun t => c424 h h8 h4 t h1 h2 h7
  have h10 : ¬ p false 3 6 := fun t => c9670 h t _x40 _x26 _x29
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c9671 h t _x40 _x26 _x29)
  have h13 : ¬ p false 0 6 := fun t => c626 h t h8 h6 h12 h2 h1
  have h14 : ¬ p false 1 4 := fun t => c56 h h8 h4 t h2 h12 h6
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : ¬ p true 3 4 := fun t => c613 h h15 _x26 h3 h16 t h11
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 1 3 := fun t => c40 h h8 h4 t h18 h2 h7
  have h20 : ¬ p false 1 5 := fun t => c68 h h8 h4 t h2 h18 h6
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c9673 h t _x40 _x26 _x29)
  have h22 : ¬ p false 0 4 := fun t => c24 h t h4 h21 h6 h12 h2
  have h23 : ¬ p false 0 3 := fun t => c32 h t h4 h21 h7 h2 h18
  have h24 : ¬ p false 0 5 := fun t => c22 h t h4 h21 h6 h18 h2
  exact c862 h h23 h22 h24 h13 h19 h14 h20 h9
theorem c9675 (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 h0
  have h2 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h0
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 1 4 := fun t => c7804 h _x23 h0 _x26 _x29 t _x38
  have h6 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 h4 _x29 _x32
  have h7 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 h4 _x29 _x32 t
  have h8 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t _x32 _x29 _x38
  exact c1858 h h1 h5 _x34 h2 h6 h8 _x39 h7
theorem c9676 (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x39 : ¬ p true 3 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1857 h _x25 _x30 _x34 _x37 _x32 _x36 _x39 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1861 h _x25 _x30 _x34 _x37 t _x32 _x36 _x39)
  exact c347 h h1 _x24 _x29 _x28 _x35 h0
theorem c9677 (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c9676 h t _x24 _x32 _x34 _x25 _x37 _x28 _x35 _x30 _x39 _x29)
  have h1 : ¬ p true 0 6 := fun t => c379 h t _x26 _x38 _x29 _x28 h0
  have h2 : ¬ p true 5 6 := fun t => c349 h _x26 _x24 _x29 _x28 h0 t
  exact c1859 h _x25 _x30 _x34 _x37 h1 _x32 _x39 h2
theorem c9678 (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 h2 t h0
  have h4 : ¬ p true 1 6 := fun t => c9675 h t h3 _x28 _x35 _x23 _x38 _x39 _x26 _x29
  have h5 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 h0
  have h6 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h0
  have h7 : ¬ p true 1 4 := fun t => c7804 h _x23 h0 _x26 _x29 t _x38
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c8254 h t h4 h2 _x38 h3 _x23 _x22 _x39 _x36 _x28 _x35 h5 _x31 _x26 _x29)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c1861 h h5 h7 h3 h6 t h4 _x36 _x39)
  exact c323 h h9 _x23 h2 _x29 _x31 h8
theorem c9679 (_x22 : p true 0 1) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 h0
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h0
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c7804 h _x23 h0 _x26 _x29 t _x38
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 h5 t h0
  have h9 : ¬ p true 1 6 := fun t => c9675 h t h8 _x28 _x35 _x23 _x38 _x39 _x26 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p true 0 3 := fun t => c9677 h t h9 h8 h1 h3 _x28 _x35 h6 _x38 _x39 _x26 _x29
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c580 h h2 h12 h7 h10 t _x19
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c9678 h t h14 _x22 _x28 _x35 _x23 _x38 _x39 _x26 _x29)
  have h16 : ¬ p true 0 6 := fun t => c373 h t _x26 h14 _x29 h5 h15
  have h17 : ¬ p true 5 6 := fun t => c277 h _x26 _x22 _x29 h5 h15 t
  exact c1859 h h1 h6 h8 h3 h16 h9 _x39 h17
theorem c9680 (_x24 : p true 0 3) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 h0
  have h2 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h0
  have h3 : ¬ p true 1 4 := fun t => c7804 h _x23 h0 _x26 _x29 t _x38
  have h4 : ¬ p true 2 4 := fun t => c107 h _x26 _x24 _x29 _x28 t h0
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c9677 h _x24 t h4 h1 h2 _x28 _x35 h3 _x38 _x39 _x26 _x29)
  exact c9675 h h5 h4 _x28 _x35 _x23 _x38 _x39 _x26 _x29
theorem c9681 (_x7 : ¬ p false 1 2) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 1 4 := fun t => c7804 h h2 h1 _x26 _x29 t h0
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 h2
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 3 4 := fun t => c71 h _x26 h2 h9 _x29 t h1
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p true 0 1 := fun t => c9679 h t h9 _x35 _x19 h2 h0 _x39 _x26 _x29
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c530 h h7 h13 t _x19 h11 h8
  have h15 : ¬ p true 0 3 := fun t => c9680 h t h9 _x35 h2 h0 _x39 _x26 _x29
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c520 h h16 h13 h4 _x19 t h8
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c325 h _x26 h2 h6 _x29 t h18
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c538 h t h13 h20 h8 h11 _x19
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c1535 h _x2 _x7 h5 t h21 h14 _x17 h17)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c1530 h _x2 _x7 h5 t h21 h14 _x17 h17)
  exact c168 h h16 h13 h4 h22 h23 h8
theorem c9682 (_x32 : p true 1 6) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 3 4 := fun t => c41 h _x23 _x22 _x29 t h0 _x35
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 h3 _x35 h0
  have h5 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 h3 t h0
  have h6 : ¬ p true 1 4 := fun t => c7804 h _x23 h0 _x26 _x29 t _x38
  have h7 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 h3 _x29 _x32
  have h8 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 h3 _x29 _x32 t
  have h9 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t _x32 _x29 _x38
  exact c1858 h h4 h6 h5 h1 h7 h9 _x39 h8
theorem c9683 (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x39 : ¬ p true 3 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1857 h _x25 _x30 _x34 _x37 _x32 _x36 _x39 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1861 h _x25 _x30 _x34 _x37 t _x32 _x36 _x39)
  exact c275 h h1 _x22 _x29 _x33 _x35 h0
theorem c9684 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 1 4 := fun t => c7804 h _x23 h2 _x26 _x29 t _x38
  have h4 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 h1 t h2
  have h5 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 h1 _x35 h2
  have h6 : ¬ p true 3 4 := fun t => c41 h _x23 _x22 _x29 t h2 _x35
  have h7 : ¬ p true 1 6 := fun t => c9682 h t _x22 _x35 _x23 _x38 _x39 _x26 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c9683 h t h7 h6 h5 h4 _x22 _x35 h1 h3 _x39 _x29)
  have h9 : ¬ p true 0 6 := fun t => c279 h t _x22 _x29 _x38 _x35 h8
  have h10 : ¬ p true 5 6 := fun t => c277 h _x26 _x22 _x29 h1 h8 t
  exact c1859 h h5 h3 h4 h6 h9 h7 _x39 h10
theorem c9685 (_x32 : p true 1 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 1 := fun t => c9684 h t _x35 _x23 h0 _x39 _x26 _x29
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : ¬ p true 1 4 := fun t => c7804 h _x23 h3 _x26 _x29 t h0
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 h7 _x29 _x32 t
  have h11 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t _x32 _x29 h0
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : ¬ p false 2 4 := fun t => c382 h h8 h2 _x7 t _x19 h12
  have h15 : ¬ p false 0 3 := fun t => c520 h t h2 h5 _x19 h12 h9
  have h16 : ¬ p false 0 4 := fun t => c392 h t h2 _x7 h13 h12 _x19
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c8970 h h16 _x35 h17 h11 _x39 _x32 _x23 t _x19 _x26 _x29)
  exact c113 h h19 h18 _x29 h20 _x35 h17
theorem c9686 (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x23 : p true 0 2) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 3 := fun t => c248 h _x4 t _x18 _x15 _x7 _x9
  have h4 : ¬ p false 1 5 := fun t => c482 h _x6 _x4 _x19 t _x7 _x15
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : ¬ p false 2 4 := fun t => c9583 h _x18 _x9 t h4 _x7 _x14 _x15 _x4 _x1 _x19 h2
  have h8 : ¬ p true 2 4 := fun t => c97 h h5 _x23 t h0 h6 _x29
  exact c13 h h7 h8
theorem c9687 (_x13 : p false 2 4) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c146 h _x6 _x1 _x7 _x13 t _x18
  have h1 : ¬ p false 5 6 := fun t => c382 h _x6 _x1 _x7 _x13 _x19 t
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  exact c669 h _x24 _x23 _x36 h3 _x40 h2
theorem c9688 (_x24 : p true 0 3) (_x4 : p false 0 4) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : ¬ p true 1 4 := fun t => c7804 h _x23 h3 _x26 _x29 t h2
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 0 1 := fun t => c9684 h t h6 _x23 h2 _x39 _x26 _x29
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c9686 h t _x4 h8 _x7 _x14 _x19 h5 _x23 h1 h0 _x26 _x29
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p true 1 2 := fun t => c9680 h _x24 t h6 _x23 h2 _x39 _x26 _x29
  have h14 : ¬ p false 2 4 := fun t => c9687 h t _x24 h10 h8 _x7 _x19 _x23 h1 h0 h3
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h15 h3 t _x29
  have h17 : ¬ p true 0 6 := fun t => c695 h t _x24 h2 h3 h15 h10
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c9117 h h0 h17 h15 h13 t h8 _x17 _x14 h9 h16 _x19 _x26 _x29)
  exact c9046 h h0 h19 _x4 h8 h18 _x19 h12 _x29
theorem c9689 (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c9681 h t h1 _x19 _x2 _x17 _x39 _x26 _x29)
  have h3 : ¬ p true 1 6 := fun t => c9685 h t h2 h1 _x19 h0 _x17 _x39 _x26 _x29
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 0 1 := fun t => c9684 h t h1 h0 h5 _x39 _x26 _x29
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p true 1 4 := fun t => c7804 h h0 h8 _x26 _x29 t h5
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 h0
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h14 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c9686 h t _x4 h7 h2 _x14 _x19 h10 h0 h12 h13 _x26 _x29
  have h17 : ¬ p true 0 3 := fun t => c9688 h t _x4 h2 _x14 _x19 h0 _x17 _x39 _x26 _x29
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c532 h h18 h7 t _x19 h15 h13
  have h20 : ¬ p false 2 4 := fun t => c246 h _x4 h18 h13 h4 h2 t
  have h21 : ¬ p false 5 6 := fun t => c520 h h18 h7 h10 _x19 t h13
  have h22 : ¬ p false 0 5 := fun t => c578 h t h18 h13 h4 h10 _x19
  exact c1520 h _x2 h11 h20 h16 h22 h19 _x17 h21
theorem c9690 (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 h1
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 1 4 := fun t => c7804 h h1 h4 _x26 _x29 t h0
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 0 1 := fun t => c9684 h t h10 h1 h0 _x39 _x26 _x29
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c9689 h t _x14 _x19 _x2 _x17 _x39 _x26 _x29
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c85 h h14 h1 h3 _x29 t h4
  have h16 : ¬ p true 1 2 := fun t => c73 h h14 h1 t _x29 h0 h4
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h18 : ¬ p false 0 3 := fun t => c532 h t h12 h17 _x19 h9 h7
  have h19 : ¬ p false 3 4 := fun t => c530 h h6 h12 h17 _x19 t h7
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h22 : ¬ p false 2 6 := fun t => c9063 h h6 h21 h12 h14 h16 h20 h10 t h1 h15 _x19 _x26 _x29
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c9061 h t h0 _x39 h11 h5 h21 h14 h16 h10 h15 h8)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  exact c667 h h14 h1 h24 h23 h0 h21
theorem c9691 (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 h0
  have h2 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h0
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 1 4 := fun t => c7804 h _x23 h0 _x26 _x29 t _x38
  have h6 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 h4 _x29 _x32 t
  have h7 : ¬ p true 0 6 := fun t => c327 h t _x23 h4 _x38 _x31 _x32
  exact c1858 h h1 h5 _x34 h2 h7 _x36 _x39 h6
theorem c9692 (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x24 : p true 0 3) (_x5 : ¬ p false 0 5) (_x7 : ¬ p false 1 2) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 h2 _x29 t h1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 0 4 := fun t => c73 h t _x23 h2 _x29 h5 h1
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 _x23
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 h8 t h1
  have h10 : ¬ p true 1 4 := fun t => c7804 h _x23 h1 _x26 _x29 t h5
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p true 1 6 := fun t => c9691 h t _x36 h0 h2 h9 _x23 h5 _x39 _x26 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c6050 h h1 _x39 _x10 _x36 h12 t _x7 h6 h11 _x5 h4 _x23 _x17 _x29)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c5202 h _x39 h6 h12 _x24 _x36 h0 t h3 h10 _x29 _x23)
  exact c263 h h14 _x22 h2 h8 h5 h13
theorem c9693 (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 h4 t h1
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 h8 _x29 t h1
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c732 h h7 t _x14 h6 h10 h0
  have h12 : ¬ p true 0 4 := fun t => c73 h t _x23 h8 _x29 h2 h1
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p true 1 4 := fun t => c7804 h _x23 h1 _x26 _x29 t h2
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h16 : ¬ p false 1 5 := fun t => c8389 h _x17 _x14 _x19 _x3 h13 h10 h6 h4 t _x26 _x29
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c9692 h t h16 h15 h11 _x7 _x22 _x23 _x17 _x39 _x26 _x29)
  have h19 : ¬ p true 1 6 := fun t => c361 h _x26 h15 h4 h18 t h17
  have h20 : ¬ p true 5 6 := fun t => c277 h _x26 _x22 _x29 h4 h18 t
  have h21 : ¬ p true 0 6 := fun t => c379 h t _x26 h2 _x29 h8 h18
  exact c1859 h h12 h14 h5 h9 h21 h19 _x39 h20
theorem c9694 (_x7 : ¬ p false 1 2) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 h3 t h0
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 h8 _x29 t h0
  have h10 : ¬ p true 0 4 := fun t => c73 h t _x23 h8 _x29 h1 h0
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c9693 h t _x7 _x22 _x14 _x19 _x23 _x17 _x39 _x26 _x29)
  have h14 : ¬ p false 2 6 := fun t => c700 h h12 h13 h7 t _x14 _x19
  have h15 : ¬ p false 5 6 := fun t => c682 h h6 h13 h11 h5 _x14 t
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  exact c277 h _x26 _x22 _x29 h3 h16 h17
theorem c9695 (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9690 h t _x19 _x2 _x17 _x39 _x26 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 1 4 := fun t => c7804 h h3 h2 _x26 _x29 t h1
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h3
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c9694 h t h12 h0 _x19 h3 _x17 _x39 _x26 _x29)
  have h14 : ¬ p false 0 4 := fun t => c9462 h t h13 h5 h7 h8 h3 h0 _x19 _x26 _x29
  have h15 : ¬ p false 1 3 := fun t => c772 h t h13 h0 _x19 h11 h9
  have h16 : ¬ p false 0 5 := fun t => c494 h h8 t h0 h13 h5 h11
  have h17 : ¬ p false 2 6 := fun t => c9463 h h9 t h13 h5 _x17 _x2 h0 _x1 _x19 _x26 _x29
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c986 h _x1 _x2 h14 h16 h15 h6 t _x17)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h20 : ¬ p false 1 6 := fun t => c770 h t h13 h0 _x19 h18 h9
  have h21 : ¬ p true 1 6 := fun t => c339 h _x26 h3 h19 t _x29 h1
  exact c11 h h20 h21
theorem c9696 (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 1 4 := fun t => c7804 h h2 h1 _x26 _x29 t h0
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 h2
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c9690 h t _x19 _x2 _x17 _x39 _x26 _x29)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c9695 h t _x19 _x2 _x17 _x39 _x26 _x29)
  have h12 : ¬ p false 1 2 := fun t => c386 h h6 h11 t h10 _x19 h9
  have h13 : ¬ p false 2 6 := fun t => c398 h h6 h11 h4 _x19 h10 t
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h16 : ¬ p true 3 4 := fun t => c71 h _x26 h2 h14 _x29 t h1
  have h17 : ¬ p true 0 4 := fun t => c73 h t h2 h14 _x29 h0 h1
  have h18 : ¬ p true 1 6 := fun t => c339 h _x26 h2 h15 t _x29 h0
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : ¬ p false 1 5 := fun t => c530 h h6 h11 t _x19 h19 h7
  have h23 : ¬ p false 0 5 := fun t => c538 h t h11 h21 h7 h19 _x19
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c1530 h _x2 h12 h5 h13 h23 h22 _x17 t)
  have h25 : ¬ p false 2 4 := fun t => c426 h h20 h11 h21 h24 h10 t
  have h26 : ¬ p false 0 3 := fun t => c520 h t h11 h4 _x19 h24 h7
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c13 h h25 t)
  have h28 : p true 0 3 := Classical.byContradiction (fun t => c3 h h26 t)
  exact c107 h _x26 h28 _x29 h14 h27 h1
theorem c9697 (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h2
  have h4 : ¬ p false 1 5 := fun t => c8418 h _x17 _x21 h0 _x3 _x16 t _x29
  have h5 : ¬ p false 0 5 := fun t => c516 h t _x1 _x9 _x16 _x18 _x21
  exact c1536 h _x2 _x7 h3 _x13 h5 h4 _x17 _x19
theorem c9698 (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 h1
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : ¬ p false 5 6 := fun t => c9697 h t _x13 _x3 _x16 _x7 _x1 _x19 _x9 _x2 _x17 _x18 _x29
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c1532 h _x2 _x7 h2 _x13 t _x17 _x19 h4)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c1533 h _x2 _x7 h2 _x13 t _x17 _x19 h4)
  exact c612 h h3 h6 h5 _x9 _x16 _x18
theorem c9699 (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x19 : ¬ p false 4 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c584 h _x4 _x3 _x18 t _x10 _x9
  have h1 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 _x9 _x16 _x18
  exact c1528 h _x2 _x7 _x12 _x15 h1 _x17 _x19 h0
theorem c9700 (_x7 : ¬ p false 1 2) (_x35 : p true 2 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p true 0 1 := fun t => c9684 h t _x35 h1 h0 _x39 _x26 _x29
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p false 4 5 := fun t => c9696 h t _x2 _x17 _x39 _x26 _x29
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 1 4 := fun t => c7804 h h1 h5 _x26 _x29 t h0
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 h1
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 3 4 := fun t => c71 h _x26 h1 h11 _x29 t h5
  have h13 : ¬ p true 0 4 := fun t => c73 h t h1 h11 _x29 h0 h5
  have h14 : ¬ p true 0 3 := fun t => c9680 h t h11 _x35 h1 h0 _x39 _x26 _x29
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c9698 h t h17 h15 _x7 h3 h4 h7 _x2 _x17 h10 _x29)
  have h19 : ¬ p false 2 6 := fun t => c168 h h17 h3 h7 h18 t h10
  have h20 : ¬ p false 1 5 := fun t => c9699 h t h19 h17 h16 h15 _x7 h4 h7 h8 _x2 h9 _x17 h10
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c1531 h _x2 _x7 h8 h19 t h20 _x17 h4)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c1527 h _x2 _x7 h8 h19 h20 _x17 h4 t)
  exact c516 h h21 h3 h7 h15 h10 h22
theorem c9701 (_x10 : p false 1 5) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x7 : p false 1 2) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 _x15 _x7 _x10
  have h1 : ¬ p false 5 6 := fun t => c414 h _x4 _x1 _x10 t _x15 _x13
  exact c1683 h _x3 _x8 _x12 _x16 h0 _x14 _x19 h1
theorem c9702 (_x13 : p false 2 4) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x7 : p false 1 2) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 _x15 _x18 t
  have h1 : ¬ p false 1 3 := fun t => c254 h _x6 _x4 _x13 _x7 t _x18
  have h2 : ¬ p false 1 5 := fun t => c9701 h t h1 _x13 h0 _x4 _x15 _x3 _x7 _x1 _x14 _x19 _x12 _x20
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c1682 h _x3 h1 _x12 h0 h2 _x14 _x19 t)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c1686 h _x3 h1 _x12 h0 t h2 _x14 _x19)
  exact c396 h h4 _x1 _x9 _x13 _x15 h3
theorem c9703 (_x4 : p false 0 4) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x3 : ¬ p false 0 3) (_x7 : p false 1 2) (_x22 : ¬ p true 0 1) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 1 4 := fun t => c7804 h _x23 h4 _x26 _x29 t h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c150 h _x4 h2 _x7 h0 _x18 t
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c9702 h t _x4 h0 _x3 _x7 h2 _x14 _x19 h6 h7 h8 _x18 h10
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c97 h h1 _x23 h14 h4 t _x29
  have h16 : ¬ p true 0 6 := fun t => c5941 h h4 _x28 h14 h12 _x23 _x17 t _x29
  exact c5483 h _x36 h16 h12 _x26 _x28 h15 h14 h5 h9 _x22 _x23
theorem c9704 (_x36 : ¬ p true 2 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 1 2 := fun t => c9680 h h3 t h2 h1 h0 _x39 _x26 _x29
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c9700 h t h2 _x2 _x17 _x39 _x26 _x29)
  have h6 : ¬ p true 0 1 := fun t => c9684 h t h2 h1 h0 _x39 _x26 _x29
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c9696 h t _x2 _x17 _x39 _x26 _x29
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 h1
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h12 : ¬ p true 1 4 := fun t => c7804 h h1 h11 _x26 _x29 t h0
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h15 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h16 : ¬ p false 0 4 := fun t => c9703 h t _x36 h4 _x3 h5 h6 _x14 h8 h1 _x17 h14 _x26 _x29
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c85 h h17 h1 h10 _x29 t h11
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c1401 h h6 h4 h12 h18 t _x36 _x39 h15)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c1397 h h6 h4 h12 h18 _x36 _x39 h15 t)
  have h21 : ¬ p true 2 4 := fun t => c707 h h19 h17 t h10 h0 h20
  have h22 : ¬ p true 3 4 := fun t => c623 h h19 h1 h10 t h11 h20
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  exact c146 h h13 h7 h5 h23 h24 h14
theorem c9705 (_x13 : p false 2 4) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x36 : p true 2 6) (_x3 : ¬ p false 0 3) (_x7 : p false 1 2) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x23 : p true 0 2) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 3 4 := fun t => c146 h _x6 _x1 _x7 _x13 t _x18
  have h2 : ¬ p false 1 3 := fun t => c254 h _x6 _x4 _x13 _x7 t _x18
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h4 : ¬ p true 5 6 := fun t => c669 h h0 _x23 _x36 t _x40 h3
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c474 h _x6 _x4 _x13 _x7 t h5
  have h7 : ¬ p false 0 5 := fun t => c476 h t _x4 _x13 _x7 _x11 h5
  exact c1686 h _x3 h2 _x12 h1 h7 h6 _x14 _x19
theorem c9706 (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c9704 h t _x3 _x14 _x2 _x17 _x39 _x26 _x29)
  have h3 : ¬ p true 1 6 := fun t => c339 h _x26 h0 h2 t _x29 h1
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 1 2 := fun t => c9680 h h6 t h5 h0 h1 _x39 _x26 _x29
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9700 h t h5 _x2 _x17 _x39 _x26 _x29)
  have h9 : ¬ p true 0 1 := fun t => c9684 h t h5 h0 h1 _x39 _x26 _x29
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c9696 h t _x2 _x17 _x39 _x26 _x29
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h13 : ¬ p true 1 4 := fun t => c7804 h h0 h12 _x26 _x29 t h1
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h0
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h18 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h19 : ¬ p false 2 4 := fun t => c9705 h t _x4 h4 h2 _x3 h8 h10 _x14 h11 h15 h0 h16 h17 h12
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 1 5 := fun t => c97 h h6 h0 h20 h12 t _x29
  have h22 : ¬ p true 0 6 := fun t => c695 h t h6 h1 h12 h20 h2
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c1398 h h9 h7 h13 h21 h22 _x39 h18 t)
  have h25 : ¬ p true 3 4 := fun t => c669 h h6 h0 h2 h24 h12 t
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h25)
  have h27 : ¬ p false 2 6 := fun t => c150 h _x4 h10 h8 t h17 h26
  have h28 : ¬ p false 5 6 := fun t => c534 h _x4 h10 h23 t h17 h26
  have h29 : ¬ p false 0 5 := fun t => c612 h h16 t h23 h14 h26 h17
  exact c1518 h _x2 h15 h19 h27 h29 _x17 h11 h28
theorem c9707 (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 1 := fun t => c9684 h t h2 h1 h0 _x39 _x26 _x29
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 h1
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 1 4 := fun t => c7804 h h1 h6 _x26 _x29 t h0
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p true 1 2 := fun t => c9680 h h9 t h2 h1 h0 _x39 _x26 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c9704 h t _x3 _x14 _x2 _x17 _x39 _x26 _x29)
  have h12 : ¬ p false 0 4 := fun t => c9706 h t _x3 _x14 _x2 _x17 _x39 _x26 _x29
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 1 5 := fun t => c85 h h13 h1 h5 _x29 t h6
  have h15 : ¬ p true 0 6 := fun t => c725 h t h13 h6 h0 h5 h11
  have h16 : ¬ p true 5 6 := fun t => c681 h h13 h9 h5 h11 t h6
  exact c1398 h h3 h10 h7 h14 h15 _x39 h8 h16
theorem c9708 (_x36 : ¬ p true 2 6) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : ¬ p false 2 4 := fun t => c148 h _x3 h2 _x7 t h1 _x18
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 1 4 := fun t => c7804 h _x23 h6 _x26 _x29 t h5
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 _x23
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : ¬ p false 0 4 := fun t => c248 h t _x3 _x18 h12 _x7 h8
  have h14 : ¬ p false 3 4 := fun t => c242 h h11 _x3 t h8 _x7 h12
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : ¬ p true 1 5 := fun t => c85 h h15 _x23 h10 _x29 t h6
  have h18 : ¬ p true 1 2 := fun t => c73 h h15 _x23 t _x29 h5 h6
  have h19 : ¬ p true 0 6 := fun t => c5941 h h6 h18 h4 h16 _x23 _x17 t _x29
  exact c5483 h _x36 h19 h16 _x26 h18 h17 h4 h7 h0 _x22 _x23
theorem c9709 (_x10 : p false 1 5) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c584 h _x4 _x3 _x18 t _x10 _x9
  have h1 : ¬ p false 0 5 := fun t => c568 h t _x3 _x16 _x20 _x11 _x10
  exact c1518 h _x2 _x12 _x13 _x15 h1 _x17 _x19 h0
theorem c9710 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c9709 h t _x16 _x15 _x4 _x11 _x13 _x3 _x19 _x9 _x12 _x2 _x17 _x18 _x20
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c1521 h _x2 _x12 _x13 _x15 t h0 _x17 _x19)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c1517 h _x2 _x12 _x13 _x15 h0 _x17 _x19 t)
  exact c516 h h1 _x1 _x9 _x16 _x18 h2
theorem c9711 (_x4 : p false 0 4) (_x11 : p false 1 6) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 2 4 := fun t => c148 h _x3 _x1 _x7 t h1 _x18
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p true 1 4 := fun t => c7804 h h6 h5 _x26 _x29 t h4
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 h6
  have h10 : ¬ p false 2 6 := fun t => c248 h _x4 _x3 _x18 t _x7 h8
  have h11 : ¬ p false 3 4 := fun t => c9710 h t h10 _x4 _x11 h2 _x3 _x1 _x19 h8 h9 _x2 _x17 _x18 h1
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c95 h _x26 h6 h3 h12 _x29 t
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c584 h _x4 _x3 _x18 t h14 h8
  have h16 : ¬ p false 0 5 := fun t => c582 h t _x3 _x18 h1 h8 h14
  exact c1518 h _x2 h9 h2 h10 h16 _x17 _x19 h15
theorem c9712 (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c9696 h t _x2 _x17 _x39 _x26 _x29
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 1 4 := fun t => c7804 h h3 h2 _x26 _x29 t h1
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h3
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : ¬ p true 0 1 := fun t => c9684 h t h12 h3 h1 _x39 _x26 _x29
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c9700 h t h12 _x2 _x17 _x39 _x26 _x29)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c9707 h t _x14 _x2 _x17 _x39 _x26 _x29)
  have h17 : ¬ p false 2 4 := fun t => c148 h h16 h14 h15 t h11 h9
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c9708 h t h16 h15 h13 h3 _x17 h9 _x26 _x29)
  have h19 : ¬ p true 1 6 := fun t => c339 h _x26 h3 h18 t _x29 h1
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c9711 h t h20 h16 h15 h14 h0 _x2 _x17 h9 _x26 _x29
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : ¬ p true 1 5 := fun t => c85 h h22 h3 h7 _x29 t h2
  have h24 : ¬ p true 1 2 := fun t => c73 h h22 h3 t _x29 h1 h2
  have h25 : ¬ p true 0 6 := fun t => c725 h t h22 h2 h1 h7 h18
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c1398 h h13 h24 h4 h23 h25 _x39 h10 t)
  have h28 : ¬ p false 0 5 := fun t => c582 h t h16 h9 h11 h5 h26
  have h29 : ¬ p true 3 4 := fun t => c667 h h22 h3 h18 h27 h1 t
  have h30 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h29)
  have h31 : ¬ p false 2 6 := fun t => c242 h h8 h16 h30 h5 h15 t
  have h32 : ¬ p false 5 6 := fun t => c536 h h16 h14 h26 t h11 h30
  exact c1518 h _x2 h6 h17 h31 h28 _x17 h0 h32
theorem c9713 (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 3 4 := fun t => c71 h _x26 h1 h3 _x29 t h2
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c9712 h t _x2 _x17 _x39 _x26 _x29)
  have h8 : ¬ p true 2 4 := fun t => c107 h _x26 _x24 _x29 h3 t h2
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c732 h h6 t h7 h9 h5 h0
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p true 0 4 := fun t => c73 h t h1 h3 _x29 h11 h2
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p true 1 4 := fun t => c7804 h h1 h2 _x26 _x29 t h11
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c9692 h _x36 t _x24 h10 _x7 _x22 h1 _x17 _x39 _x26 _x29)
  exact c470 h h6 h13 h15 h17 h7 h16
theorem c9714 (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 4 := fun t => c107 h _x26 _x24 _x29 h1 t h0
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 4 := fun t => c73 h t h3 h1 _x29 h4 h0
  have h6 : ¬ p true 3 4 := fun t => c71 h _x26 h3 h1 _x29 t h0
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 h3
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c7804 h h3 h0 _x26 _x29 t h4
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c9713 h t _x22 _x7 _x24 _x2 _x17 _x39 _x26 _x29)
  have h11 : ¬ p true 1 6 := fun t => c339 h _x26 h3 h10 t _x29 h4
  have h12 : ¬ p true 5 6 := fun t => c277 h _x26 _x22 _x29 h8 h10 t
  have h13 : ¬ p true 0 6 := fun t => c379 h t _x26 h4 _x29 h1 h10
  exact c1859 h h5 h9 h2 h6 h13 h11 _x39 h12
theorem c9715 (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9712 h t _x2 _x17 _x39 _x26 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 1 4 := fun t => c7804 h h3 h2 _x26 _x29 t h1
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h3
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 3 4 := fun t => c71 h _x26 h3 h11 _x29 t h2
  have h13 : ¬ p true 0 4 := fun t => c73 h t h3 h11 _x29 h1 h2
  have h14 : ¬ p true 2 4 := fun t => c107 h _x26 _x24 _x29 h11 t h2
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p true 0 1 := fun t => c9714 h t _x7 _x24 _x2 _x17 _x39 _x26 _x29
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c406 h h8 h17 t h0 h15 h10
  have h19 : ¬ p false 5 6 := fun t => c394 h h8 h17 h5 h15 h0 t
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : ¬ p true 1 6 := fun t => c325 h _x26 h3 h7 _x29 t h21
  have h23 : ¬ p true 2 6 := fun t => c345 h _x24 h3 t h21 h20 _x29
  have h24 : ¬ p true 0 6 := fun t => c311 h t h3 h11 _x29 h1 h21
  exact c5202 h _x39 h13 h22 _x24 h23 h20 h24 h12 h4 _x29 h3
theorem c9716 (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x6 : p false 0 6) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 5 6 := fun t => c466 h _x6 h3 h1 _x7 _x14 t
  have h5 : ¬ p false 1 5 := fun t => c470 h _x6 h3 h1 t _x14 h0
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h8 : ¬ p true 1 6 := fun t => c325 h _x26 _x23 _x33 _x29 t h6
  have h9 : ¬ p true 0 6 := fun t => c323 h t _x23 _x33 _x29 h7 h6
  have h10 : ¬ p true 3 4 := fun t => c69 h _x23 _x22 h7 h2 t _x33
  exact c5202 h _x39 _x25 h8 _x24 _x36 h7 h9 h10 _x30 _x29 _x23
theorem c9717 (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h2
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 2 4 := fun t => c35 h _x26 h5 _x29 h4 t h0
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c9712 h t _x2 _x17 _x39 _x26 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : ¬ p true 1 4 := fun t => c7804 h h2 h0 _x26 _x29 t h1
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c9715 h t _x24 _x2 _x17 _x39 _x26 _x29)
  have h15 : ¬ p false 0 5 := fun t => c494 h h11 t h10 h14 h13 h9
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c9716 h t _x36 h5 h14 _x24 h10 h4 h12 h2 h11 _x39 _x26 _x29)
  have h19 : ¬ p true 1 5 := fun t => c85 h h18 h2 h4 _x29 t h0
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c840 h h20 h13 t h16 h17 h10
  have h22 : ¬ p false 0 4 := fun t => c470 h h11 t h13 h20 h10 h17
  have h23 : ¬ p false 1 3 := fun t => c822 h h20 t h16 h9 h7 h10
  exact c986 h _x1 _x2 h22 h15 h23 h3 h21 _x17
theorem c9718 (_x1 : ¬ p false 0 1) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9712 h t _x2 _x17 _x39 _x26 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p true 1 4 := fun t => c7804 h h6 h5 _x26 _x29 t h4
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c9715 h t _x24 _x2 _x17 _x39 _x26 _x29)
  have h10 : ¬ p false 0 5 := fun t => c494 h h3 t h2 h9 h8 h1
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 h6
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p true 2 4 := fun t => c35 h _x26 h14 _x29 h12 t h5
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c9717 h t _x1 _x24 _x2 _x17 _x39 _x26 _x29)
  have h18 : ¬ p true 5 6 := fun t => c277 h _x26 h14 _x29 h12 h17 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 0 4 := fun t => c466 h h3 t h8 h9 h2 h19
  have h21 : ¬ p false 1 3 := fun t => c824 h h8 t h13 h19 h2 h16
  have h22 : ¬ p false 3 4 := fun t => c774 h h8 h9 h2 h19 h13 t
  exact c986 h _x1 _x2 h20 h10 h21 h11 h22 _x17
theorem c9719 (_x4 : p false 0 4) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x23 : p true 0 2) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 _x7 _x14 t
  have h2 : ¬ p false 1 5 := fun t => c470 h _x6 _x4 _x9 t _x14 _x15
  have h3 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 _x15 _x18 t
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c1684 h _x3 t _x12 h3 _x5 h2 _x19 h1)
  have h6 : ¬ p true 2 4 := fun t => c97 h h0 _x23 t _x40 h4 _x29
  have h7 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 h5 _x18 _x15 t
  exact c13 h h7 h6
theorem c9720 (_x36 : ¬ p true 2 6) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9718 h t h0 _x2 _x17 _x39 _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9712 h t _x2 _x17 _x39 _x26 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 1 4 := fun t => c7804 h h8 h7 _x26 _x29 t h6
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c9715 h t h0 _x2 _x17 _x39 _x26 _x29)
  have h12 : ¬ p false 0 5 := fun t => c494 h h5 t h4 h11 h10 h3
  have h13 : ¬ p false 4 5 := fun t => c9696 h t _x2 _x17 _x39 _x26 _x29
  have h14 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 h8
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h18 : ¬ p false 0 4 := fun t => c9719 h t h17 h1 h12 h11 _x3 h4 h13 h10 h14 h8 h5 h16 h7 _x29
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 1 5 := fun t => c85 h h19 h8 h15 _x29 t h7
  have h21 : ¬ p true 1 2 := fun t => c73 h h19 h8 t _x29 h6 h7
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h23 : ¬ p false 3 4 := fun t => c840 h h22 h10 t h16 h17 h4
  have h24 : ¬ p false 2 4 := fun t => c406 h h5 h1 h22 h4 t h3
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h27 : ¬ p true 0 6 := fun t => c5941 h h7 h21 h26 h25 h8 _x17 t _x29
  have h28 : ¬ p true 0 1 := fun t => c45 h h8 t _x29 h6 h7 h26
  exact c1401 h h28 h21 h9 h20 h27 _x36 _x39 h2
theorem c9721 (_x4 : p false 0 4) (_x36 : p true 2 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 1 4 := fun t => c7804 h h5 h4 _x26 _x29 t h3
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c494 h h2 t _x14 _x7 h7 h1
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 h5
  have h11 : ¬ p false 5 6 := fun t => c466 h h2 _x4 h7 _x7 _x14 t
  have h12 : ¬ p false 2 6 := fun t => c9719 h _x4 t _x1 h8 _x7 _x3 _x14 _x19 h7 h10 h5 h2 _x18 h4 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c1518 h _x2 h10 t h12 h8 _x17 _x19 h11)
  have h15 : ¬ p true 1 5 := fun t => c345 h h9 h5 _x36 h13 t _x29
  have h16 : ¬ p false 1 5 := fun t => c406 h h2 _x1 t _x14 h14 h1
  exact c10 h h16 h15
theorem c9722 (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9712 h t _x2 _x17 _x39 _x26 _x29)
  have h1 : ¬ p false 4 5 := fun t => c9696 h t _x2 _x17 _x39 _x26 _x29
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 h3
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 1 4 := fun t => c7804 h h3 h6 _x26 _x29 t h2
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c9715 h t h12 _x2 _x17 _x39 _x26 _x29)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c9718 h t h12 _x2 _x17 _x39 _x26 _x29)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c9720 h t _x3 _x2 _x17 _x39 _x26 _x29)
  have h16 : ¬ p false 0 4 := fun t => c9721 h t h15 h14 h13 _x3 h0 h1 _x2 _x17 h9 _x26 _x29
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c85 h h17 h3 h5 _x29 t h6
  have h19 : ¬ p true 1 2 := fun t => c73 h h17 h3 t _x29 h2 h6
  have h20 : ¬ p true 0 6 := fun t => c725 h t h17 h6 h2 h5 h15
  have h21 : ¬ p true 5 6 := fun t => c681 h h17 h12 h5 h15 t h6
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1398 h t h19 h7 h18 h20 _x39 h10 h21)
  have h24 : ¬ p false 2 4 := fun t => c406 h h8 h14 h22 h0 t h11
  have h25 : ¬ p true 2 4 := fun t => c35 h _x26 h23 _x29 h5 t h6
  exact c13 h h24 h25
theorem c9723 (_x22 : p true 0 1) (_x28 : p true 1 2) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 h0
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 1 4 := fun t => c7804 h _x23 h0 _x26 _x29 t _x38
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 h4 t h0
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c704 h h2 _x3 h6 t _x14 h8
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c325 h _x26 _x23 h4 _x29 t h10
  have h12 : ¬ p true 2 6 := fun t => c277 h _x26 _x22 _x29 h4 t h10
  have h13 : ¬ p true 0 6 := fun t => c263 h t _x22 _x28 h4 _x38 h10
  exact c8241 h h11 h5 h13 h4 h7 _x22 _x39 h12 _x28 h1 _x26
theorem c9724 (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c9722 h t _x2 _x17 _x39 _x26 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9712 h t _x2 _x17 _x39 _x26 _x29)
  have h2 : ¬ p false 4 5 := fun t => c9696 h t _x2 _x17 _x39 _x26 _x29
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 1 4 := fun t => c7804 h h5 h4 _x26 _x29 t h3
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 h5
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 3 4 := fun t => c71 h _x26 h5 h11 _x29 t h4
  have h13 : ¬ p true 0 4 := fun t => c73 h t h5 h11 _x29 h3 h4
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : ¬ p true 0 1 := fun t => c9723 h t h11 h0 h1 h5 h3 _x39 _x26 _x29
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c9698 h t h0 h14 _x7 h17 h2 h7 _x2 _x17 h10 _x29)
  have h19 : ¬ p false 0 5 := fun t => c732 h h9 t h1 h18 h14 h10
  have h20 : ¬ p false 5 6 := fun t => c704 h h15 h0 h10 t h1 h18
  have h21 : ¬ p false 2 6 := fun t => c168 h h0 h17 h7 h18 t h10
  exact c1528 h _x2 _x7 h8 h21 h19 _x17 h2 h20
theorem c9725 (_x15 : p false 2 6) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c248 h t _x3 _x18 _x15 _x7 _x9
  have h1 : ¬ p false 3 4 := fun t => c242 h _x6 _x3 t _x9 _x7 _x15
  exact c986 h _x1 _x2 h0 _x5 _x8 _x12 h1 _x17
theorem c9726 (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 1 4 := fun t => c7804 h h5 h4 _x26 _x29 t h3
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c494 h h2 t _x14 _x7 h7 h1
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 h5
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 2 4 := fun t => c35 h _x26 h11 _x29 h10 t h4
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c226 h h2 _x3 t _x7 h13 h1
  have h15 : ¬ p false 2 6 := fun t => c9725 h t h14 _x1 h8 _x7 _x3 h7 h9 _x2 h2 _x17 _x18
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c339 h _x26 h5 h16 t _x29 h3
  have h18 : ¬ p true 5 6 := fun t => c277 h _x26 h11 _x29 h10 h16 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : ¬ p false 0 4 := fun t => c246 h t _x3 _x18 h19 _x7 h13
  have h22 : ¬ p false 3 4 := fun t => c244 h h2 _x3 t h13 _x7 h19
  exact c8442 h h22 _x2 h8 h7 _x14 h21 _x1 h9 _x17 h20 h13
end A5.SevenCert
