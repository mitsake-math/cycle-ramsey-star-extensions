import A5Seven095
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c20713 (_x42 : p true 5 6) (_x9 : p false 1 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h6 : ¬ p false 2 3 := fun t => c20712 h t _x23 _x37
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c179 h h5 h4 t h2 h7 _x37
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c20710 h t _x23 _x37)
  have h11 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c17144 h t h14 h3
  have h16 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p true 0 5 := fun t => c717 h t h5 _x37 h7 h2 _x42
  have h19 : ¬ p true 3 5 := fun t => c667 h h5 _x23 h2 _x42 t _x37
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h22 : ¬ p false 2 5 := fun t => c18888 h h17 h10 t h20 h9
  have h23 : ¬ p false 4 5 := fun t => c578 h h20 h10 h17 h9 _x9 t
  have h24 : ¬ p false 4 6 := fun t => c582 h h20 h10 h17 t _x9 h0
  have h25 : ¬ p false 3 4 := fun t => c612 h h12 h20 h0 _x9 t h17
  have h26 : ¬ p false 0 2 := fun t => c19013 h h0 h12 h17 h21 t
  exact c1468 h h26 h6 h22 h1 h15 h25 h23 h24
theorem c20714 (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 2 3 := fun t => c20712 h t _x23 _x37
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c20710 h t _x23 _x37)
  have h5 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h12 : ¬ p false 0 4 := fun t => c17144 h t h10 h11
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h11)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h15 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h18 : ¬ p true 5 6 := fun t => c20713 h t h17 _x23 _x37
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 2 5 := fun t => c18974 h h19 h8 t h10 h4
  have h21 : ¬ p false 4 5 := fun t => c550 h h8 h4 h10 h17 t h19
  have h22 : ¬ p false 0 2 := fun t => c18982 h h0 h4 h16 h19 t
  have h23 : ¬ p false 3 4 := fun t => c562 h h8 h4 t h17 h0 h19
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c1468 h h22 h2 h20 h5 h12 h23 h21 t)
  have h26 : ¬ p false 3 5 := fun t => c570 h h8 h4 t h0 h17 h25
  have h27 : ¬ p false 0 5 := fun t => c552 h t h4 h10 h17 h25 h19
  have h28 : p true 3 5 := Classical.byContradiction (fun t => c17 h h26 t)
  have h29 : p true 0 5 := Classical.byContradiction (fun t => c5 h h27 t)
  have h30 : ¬ p true 1 2 := fun t => c31 h h13 h14 t h24 h28 _x37
  have h31 : ¬ p true 4 6 := fun t => c727 h h29 h13 t h6 h3 h28
  exact c1388 h h30 h9 _x30 h1 h7 h15 h31 h18
theorem c20715 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x6 : p false 0 6) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c558 h _x5 _x3 _x8 _x11 _x20 t
  have h2 : ¬ p false 1 4 := fun t => c570 h _x6 _x3 _x17 h0 t _x20
  have h3 : ¬ p false 3 4 := fun t => c568 h _x5 _x3 t _x20 _x11 h0
  exact c1471 h _x2 _x12 _x14 _x15 _x4 h2 h3 h1
theorem c20716 (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x6 : p false 0 6) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c18974 h _x21 _x6 t _x8 _x3
  have h2 : ¬ p false 0 2 := fun t => c18982 h h0 _x3 _x18 _x21 t
  have h3 : ¬ p false 4 6 := fun t => c20715 h t _x17 _x5 h2 h1 _x11 _x12 _x3 _x15 _x6 _x4 _x8
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c18364 h _x5 _x18 _x6 h3 _x11 _x8 h2 h1 _x17 t _x19)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c1469 h h2 _x12 h1 _x15 _x4 t _x19 h3)
  exact c562 h _x6 _x3 h4 h5 h0 _x21
theorem c20717 (_x21 : p false 5 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c20714 h t _x23 _x37)
  have h2 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h7 : ¬ p false 2 3 := fun t => c20712 h t _x23 _x37
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c179 h h6 h5 t h3 h8 _x37
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c20710 h t _x23 _x37)
  have h12 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c17144 h t h15 h4
  have h17 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 2 5 := fun t => c18974 h _x21 h13 t h15 h11
  have h20 : ¬ p false 0 2 := fun t => c18982 h h0 h11 h18 _x21 t
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : ¬ p true 0 5 := fun t => c51 h t h5 h1 _x37 h8 h21
  have h23 : ¬ p true 3 5 := fun t => c53 h _x23 h5 h1 _x37 t h21
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h23)
  have h26 : ¬ p false 4 6 := fun t => c20715 h t h25 h24 h20 h19 h10 h7 h11 h2 h13 h16 h15
  have h27 : p false 4 5 := Classical.byContradiction (fun t => c20716 h t h25 h24 _x21 h10 h7 h11 h2 h13 h16 h15 h18)
  have h28 : ¬ p false 1 4 := fun t => c618 h h13 h24 h27 t h15 h18
  have h29 : ¬ p false 3 4 := fun t => c620 h h13 h24 h27 t h15 h10
  exact c1470 h h20 h7 h19 h2 h16 h28 h29 h26
theorem c20718 (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h6 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h7 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c20710 h t _x23 _x37)
  have h10 : ¬ p false 2 3 := fun t => c20712 h t _x23 _x37
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c179 h h5 h4 t h8 h11 _x37
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c20714 h t _x23 _x37)
  have h15 : ¬ p false 5 6 := fun t => c20717 h t _x23 _x37
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c717 h t h5 _x37 h11 h8 h16
  have h18 : ¬ p true 3 5 := fun t => c667 h h5 _x23 h8 h16 t _x37
  have h19 : ¬ p true 4 5 := fun t => c401 h _x23 h4 h14 t h16 h8
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c1899 h h17 h0 h18 h19 h6 h12 h1 t)
  have h22 : ¬ p false 2 5 := fun t => c18888 h h2 h9 t h20 h13
  have h23 : ¬ p true 2 5 := fun t => c405 h _x23 h4 h14 h21 h16 t
  exact c14 h h22 h23
theorem c20719 (_x8 : p false 1 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19999 h _x21 _x3 _x2 _x17 _x1 _x8 h0 t _x14)
  have h2 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 _x8 _x17 h1 t
  have h3 : ¬ p false 1 4 := fun t => c19609 h _x14 _x17 _x2 _x8 _x3 _x1 t
  have h4 : ¬ p false 3 4 := fun t => c18933 h _x5 t _x2 _x8 h1
  exact c20036 h _x6 _x21 h2 _x1 _x15 _x17 h3 h4 h0 _x2 _x14
theorem c20720 (_x17 : p false 3 5) (_x5 : p false 0 5) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 2 6 := fun t => c18923 h h0 h2 _x3 _x5 t
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h2 t h6
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h6)
  have h10 : ¬ p false 0 6 := fun t => c19013 h h0 t h2 _x17 h6
  have h11 : ¬ p false 1 6 := fun t => c18937 h _x17 h2 h6 t _x5
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : ¬ p true 2 5 := fun t => c715 h h12 h9 _x37 _x33 t h8
  have h15 : ¬ p true 0 1 := fun t => c179 h h9 t h13 h4 _x33 _x37
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h18 : ¬ p false 1 3 := fun t => c20719 h t h17 h16 h10 _x17 h3 _x5 h7 _x3 h6
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c8 h h18 t)
  have h20 : ¬ p true 1 4 := fun t => c253 h h12 h9 t h19 _x33 h4
  have h21 : ¬ p true 2 4 := fun t => c257 h h12 h9 t _x33 h19 h13
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  exact c92 h _x3 h6 h23 h22 h0 _x17
theorem c20721 (_x6 : ¬ p false 0 6) (_x17 : ¬ p false 3 5) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 1 3 := fun t => c6727 h _x17 _x6 t
  have h5 : ¬ p true 2 4 := fun t => c707 h h3 h2 t _x33 h1 _x42
  have h6 : ¬ p true 4 5 := fun t => c725 h h3 h2 t h1 _x33 _x36
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  exact c96 h _x3 _x2 h8 h9 h0 h7
theorem c20722 (_x14 : p false 2 5) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h4 t h2
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p false 2 6 := fun t => c18923 h h0 h4 _x3 _x5 t
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 3 5 := fun t => c20720 h t _x5 h7 _x3 _x37
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c20721 h t h10 h9 h7 h6 _x3 h2)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h14 : ¬ p false 1 6 := fun t => c332 h _x3 h2 _x14 h0 t h4
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c547 h h13 t h15 h6 h12 _x37
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c330 h h11 h2 _x14 h0 t h4
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c8 h h18 t)
  have h20 : ¬ p false 4 6 := fun t => c19097 h h0 h19 t h10 _x14 _x5
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h10 t h19)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c1712 h h18 _x12 t h10 h14 h8 h20 h5)
  have h23 : ¬ p true 2 4 := fun t => c707 h h21 h13 t h7 h12 h6
  have h24 : ¬ p false 2 4 := fun t => c60 h _x3 h17 h0 _x14 t h22
  exact c13 h h24 h23
theorem c20723 (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x42 : p true 5 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : ¬ p true 1 6 := fun t => c835 h t _x30 _x37 _x33 _x35 _x42
  have h3 : ¬ p true 1 2 := fun t => c787 h _x30 t _x36 _x42 _x38 _x37
  exact c899 h h1 _x24 _x26 _x27 h3 _x29 h0 h2
theorem c20724 (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h6 t h3
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c715 h t h4 _x37 _x33 _x35 h8
  have h10 : ¬ p true 0 5 := fun t => c717 h t h4 _x37 _x33 _x36 h8
  have h11 : ¬ p true 0 3 := fun t => c697 h h4 t _x38 h8 _x36 _x34
  have h12 : ¬ p true 1 4 := fun t => c20723 h t h11 _x29 h9 _x35 _x38 h10 _x36 _x33 h8 _x37
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c897 h h2 h11 h10 h9 _x29 h12 h1 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c901 h h2 h11 h10 h9 t _x29 h12 h1)
  exact c755 h h13 h14 _x34 _x37 _x38 h8
theorem c20725 (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h5 t h3
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h3)
  have h9 : ¬ p false 2 6 := fun t => c18923 h h0 h5 _x3 _x5 t
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c717 h t h8 _x37 h1 h10 h7
  have h12 : ¬ p false 3 5 := fun t => c20720 h t _x5 h1 _x3 _x37
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c20721 h t h12 h10 h1 h7 _x3 h3)
  have h15 : ¬ p false 2 5 := fun t => c20722 h t _x5 _x12 _x3 _x37
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : ¬ p true 0 6 := fun t => c715 h t h8 _x37 h1 h16 h7
  have h18 : ¬ p true 1 3 := fun t => c11418 h h12 h17 t
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h18)
  have h20 : ¬ p true 2 4 := fun t => c20724 h t h18 h16 h13 h10 h1 _x3 _x37
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h22 : ¬ p false 4 6 := fun t => c18961 h t h14 h21 _x3 h19
  have h23 : ¬ p false 1 4 := fun t => c210 h h14 h3 h21 t h19 h5
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h22 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h26 : ¬ p true 0 3 := fun t => c693 h h8 t h13 h16 h10 h24
  exact c20723 h h25 h26 h18 h17 h16 h13 h11 h10 h1 h7 _x37
theorem c20726 (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p false 0 5 := fun t => c20725 h t _x12 _x3 _x37
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c18026 h t _x3 h2 h6
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h11 t h2
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c717 h h4 h9 _x37 h8 t h13
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c330 h _x6 h2 t h0 h6 h11
  have h17 : ¬ p false 1 6 := fun t => c18031 h h11 _x3 _x6 t h16 h2 h6 h15
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : ¬ p true 1 4 := fun t => c835 h h19 t _x37 h8 h18 h13
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c230 h _x6 _x3 h6 h21 t h15
  have h23 : ¬ p false 3 4 := fun t => c19032 h h21 t _x3 _x6 h15
  have h24 : ¬ p false 4 6 := fun t => c19034 h h21 t h2 _x3 h11
  exact c17956 h _x17 h12 h22 h11 h7 h23 h24 _x3 h16 h15
theorem c20727 (_x14 : p false 2 5) (_x38 : p true 3 5) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h4 t h2
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h8 : ¬ p false 1 6 := fun t => c332 h _x3 h2 _x14 h0 t h4
  have h9 : ¬ p false 0 1 := fun t => c288 h _x3 t h0 _x14 _x15 h4
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  exact c547 h h7 h11 h10 h6 _x38 _x37
theorem c20728 (_x6 : p false 0 6) (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h4 t h2
  exact c20726 h _x6 h5 _x12 _x3 _x37
theorem c20729 (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h4 t h2
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p false 0 5 := fun t => c20725 h t _x12 _x3 _x37
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c10284 h h10 t
  have h12 : ¬ p true 2 6 := fun t => c717 h h10 h7 _x37 h8 t h6
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c20728 h t _x12 _x3 _x37
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c715 h h15 h7 _x37 h8 t h6
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c332 h _x3 h2 h17 h0 t h4
  have h19 : ¬ p false 0 1 := fun t => c288 h _x3 t h0 h17 h13 h4
  have h20 : ¬ p true 3 5 := fun t => c20727 h h17 t h13 _x3 _x37
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h24 : ¬ p true 1 2 := fun t => c261 h h15 h7 _x37 h8 t h21
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c1449 h h1 h24 h16 h12 t h11 h20 h3)
  have h26 : ¬ p true 4 5 := fun t => c549 h h25 h22 h21 h6 t _x37
  have h27 : ¬ p true 1 4 := fun t => c565 h h10 h25 _x37 t h21 h6
  have h28 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h26)
  have h29 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h27)
  exact c19022 h h29 h4 h13 h28 h23
theorem c20730 (_x24 : p true 0 3) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c292 h h4 t h0 _x17 h2 _x15
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c549 h _x24 h6 _x32 _x42 t _x37
  have h8 : ¬ p true 1 4 := fun t => c565 h _x26 _x24 _x37 t _x32 _x42
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  exact c19022 h h10 h2 _x15 h9 _x17
theorem c20731 (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h2 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h5 t h3
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h3)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c1444 h h2 t _x35 _x36 _x24 h1 _x38 h4)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c1449 h h2 t _x35 _x36 _x24 h1 _x38 h4)
  exact c477 h _x26 h8 h9 h10 _x32 h7
theorem c20732 (_x28 : p true 1 2) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 0 5 := fun t => c18923 h h0 h2 _x3 t _x15
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h2 t h8
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h8)
  have h12 : ¬ p true 4 5 := fun t => c393 h h11 _x22 _x28 _x36 h10 t
  have h13 : ¬ p true 2 4 := fun t => c15153 h h11 h10 _x27 h12 _x28 t _x22 _x32 _x37 h5
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  exact c818 h h0 h6 h2 _x15 h15 h14
theorem c20733 (_x35 : ¬ p true 2 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h4 t h2
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c18923 h h0 h4 _x3 t _x15
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 1 6 := fun t => c340 h _x3 h2 _x15 t h0 _x17
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c20730 h t h10 h8 _x15 _x17 h6 _x37
  have h12 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h15 : ¬ p false 0 1 := fun t => c292 h h2 t h0 _x17 h4 _x15
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c547 h h14 h16 h10 h6 t _x37
  have h18 : ¬ p false 0 6 := fun t => c19013 h h0 t h4 _x17 h2
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c20731 h t _x35 h11 h17 h10 h8 _x3 _x37)
  have h21 : ¬ p true 1 2 := fun t => c20732 h t h20 h16 h10 _x15 h19 _x3 _x37
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c1459 h h1 h21 t _x35 h11 h12 h17 h3)
  have h23 : ¬ p true 1 4 := fun t => c397 h h8 h16 t h22 h20 h6
  have h24 : ¬ p false 1 4 := fun t => c19520 h _x14 _x3 h14 _x17 h13 h2 h16 h22 h20 t _x37
  exact c9 h h24 h23
theorem c20734 (_x35 : p true 2 5) (_x24 : ¬ p true 0 3) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 0 5 := fun t => c18923 h h0 h2 _x3 t _x15
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h2 t h8
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h8)
  have h12 : ¬ p true 3 5 := fun t => c547 h h11 _x22 _x32 h10 t _x37
  have h13 : ¬ p true 2 4 := fun t => c427 h h11 _x22 _x32 h10 _x35 t
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c818 h h0 h6 h2 _x15 h14 t
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 2 6 := fun t => c421 h h11 _x22 _x32 t _x35 h16
  have h18 : ¬ p true 1 2 := fun t => c485 h _x27 h11 h16 _x35 t _x32
  exact c1454 h h7 h18 h13 h17 _x24 h5 h12 h1
theorem c20735 (_x15 : p false 2 6) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 0 6 := fun t => c19013 h h0 t h2 _x17 h4
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h2 t h4
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p false 0 5 := fun t => c18923 h h0 h2 _x3 t _x15
  have h10 : ¬ p false 1 6 := fun t => c340 h _x3 h4 _x15 t h0 _x17
  have h11 : ¬ p false 0 1 := fun t => c292 h h4 t h0 _x17 h2 _x15
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h15 : ¬ p true 0 3 := fun t => c20730 h t h13 h12 _x15 _x17 h8 _x37
  have h16 : ¬ p true 2 5 := fun t => c20734 h t h15 h14 h13 _x15 h6 _x3 _x37
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  exact c20733 h h16 h17 _x15 _x17 _x3 _x37
theorem c20736 (_x19 : p false 4 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h2 : ¬ p false 2 4 := fun t => c96 h _x3 _x2 t _x19 h0 _x8
  have h3 : ¬ p false 3 4 := fun t => c18952 h h0 t _x19 _x2 _x3
  have h4 : ¬ p false 1 4 := fun t => c19028 h _x17 t _x3 _x19 _x2
  exact c17372 h _x21 h3 h0 h2 h4 _x3 _x2 _x14 _x15 _x6 h1
theorem c20737 (_x8 : p false 1 3) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h1 : ¬ p false 4 5 := fun t => c20736 h t _x8 _x14 _x15 _x6 _x17 _x21 _x3 _x2
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c17367 h h1 _x15 _x6 _x8 t)
  exact c20000 h _x3 _x2 _x14 _x17 h2 _x8 h0 h1
theorem c20738 (_x22 : p true 0 1) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c20735 h t _x17 _x3 _x37
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c19013 h h0 t h7 _x17 h4
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h7 t h4
  have h11 : ¬ p false 1 3 := fun t => c20737 h t _x14 h1 h8 _x17 h10 _x3 h4
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c259 h h9 h5 _x37 h12 t h2
  have h14 : ¬ p false 1 6 := fun t => c332 h _x3 h4 _x14 h0 t h7
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h17 : ¬ p true 2 3 := fun t => c179 h h5 _x22 h15 h2 t _x37
  have h18 : ¬ p true 2 4 := fun t => c159 h h9 _x22 h12 _x37 t h2
  exact c19651 h h16 h17 _x22 h13 h5 h15 h3 h12 h18 _x37
theorem c20739 (_x13 : p false 2 4) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : ¬ p false 4 5 := fun t => c19026 h _x1 _x3 t _x13 _x17
  exact c19984 h _x13 _x15 _x21 _x12 _x3 _x17 _x1 _x2 _x5 h0 h1 _x14
theorem c20740 (_x14 : p false 2 5) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c20735 h t _x17 _x3 _x37
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c19013 h h0 t h3 _x17 h5
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h9 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h3 t h5
  have h10 : ¬ p false 1 6 := fun t => c332 h _x3 h5 _x14 h0 t h3
  have h11 : ¬ p false 1 3 := fun t => c20737 h t _x14 h1 h6 _x17 h9 _x3 h5
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h12
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p true 0 1 := fun t => c20738 h t _x14 _x17 _x3 _x37
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c4881 h t _x3 h16 h5
  have h18 : ¬ p false 2 4 := fun t => c20739 h t h16 h14 _x14 h1 _x17 h8 h9 _x3 h5
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p false 1 4 := fun t => c19636 h h10 _x14 _x17 h7 h17 h12 _x3 h16 h19 t _x37
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19986 h h1 h8 _x3 _x17 h16 h5 h12 h17 t _x14 h7 h19 _x37)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c20060 h h6 h10 h20 t h16 h18 h17 _x3 h9 _x14)
  exact c68 h h5 h16 h0 h21 h22 h8
theorem c20741 (_x19 : p false 4 5) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 0 4 := fun t => c4881 h t _x3 h3 h2
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c19013 h h0 t h6 _x17 h2
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p false 2 6 := fun t => c20735 h t _x17 _x3 _x37
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h12 : ¬ p false 2 5 := fun t => c20740 h t _x17 _x3 _x37
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c719 h h8 h11 _x37 t h13 h10
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h16 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h6 t h2
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p false 2 4 := fun t => c66 h _x3 h3 h0 _x19 t h15
  have h19 : ¬ p false 3 4 := fun t => c68 h h2 h3 h0 _x19 t h15
  have h20 : ¬ p false 1 4 := fun t => c19028 h _x17 t _x3 _x19 h2
  have h21 : ¬ p true 0 5 := fun t => c20527 h _x22 h13 h14 h17 h10 h8 _x19 t _x24 h11 _x17 h3 _x37
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1835 h h4 h20 h18 h19 h7 t h9 h16)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  exact c18937 h _x17 h6 h2 h22 h23
theorem c20742 (_x5 : p false 0 5) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c20735 h t _x17 _x3 _x37
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c19013 h h0 t h3 _x17 h5
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h8 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h3 t h5
  have h9 : ¬ p false 1 6 := fun t => c328 h _x5 h5 h7 h3 t h0
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c19611 h h8 h1 t h7 _x5 h6 _x19 _x13 _x4 h5)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c1830 h _x4 t _x13 _x19 h6 h9 h1 h8)
  exact c18932 h _x17 h10 h11 h5 _x5
theorem c20743 (_x32 : p true 1 6) (_x26 : p true 0 5) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 4 := fun t => c473 h _x26 _x25 t _x32 _x36 _x35
  have h2 : ¬ p true 1 2 := fun t => c477 h _x26 _x25 _x34 t _x32 _x42
  exact c1259 h _x22 h2 h1 h0 _x24 _x33 _x38 _x39
theorem c20744 (_x26 : p true 0 5) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h2 : ¬ p true 1 6 := fun t => c20743 h t _x26 _x24 _x34 _x22 _x38 _x33 _x35 _x36 _x42 _x25 _x39
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c1249 h _x22 t h0 h2 _x24 _x33 _x38 _x39)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c1244 h _x22 t h0 h2 _x24 _x33 _x38 _x39)
  exact c13813 h h4 _x33 _x42 h0 _x22 _x40 _x25 _x26 h2 _x27 h1 h3
theorem c20745 (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 0 4 := fun t => c4881 h t _x3 h3 h2
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c19013 h h0 t h6 _x17 h2
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p false 2 6 := fun t => c20735 h t _x17 _x3 _x37
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h12 : ¬ p false 2 5 := fun t => c20740 h t _x17 _x3 _x37
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c719 h h8 h11 _x37 t h13 h10
  have h15 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h6 t h2
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c715 h h8 h11 _x37 t h13 h16
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h19 : ¬ p true 0 3 := fun t => c683 h h8 t _x37 _x34 h13 h16
  have h20 : ¬ p false 4 5 := fun t => c20741 h t h19 _x22 _x17 _x3 _x37
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h22 : ¬ p true 0 5 := fun t => c20744 h t h21 h19 _x34 _x22 h14 h17 h13 h10 h8 h16 h11 h5
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h24 : ¬ p false 1 6 := fun t => c328 h h23 h2 h18 h6 t h0
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c20742 h h23 t h20 h4 _x17 _x3 _x37)
  have h26 : ¬ p false 3 4 := fun t => c18931 h t h3 _x17 h25 h23
  have h27 : ¬ p false 1 4 := fun t => c92 h _x3 h2 h25 t h0 _x17
  exact c1825 h h4 h27 h26 h20 h7 h24 h9 h15
theorem c20746 (_x22 : ¬ p true 0 1) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c19013 h h0 t h3 _x17 h5
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c20735 h t _x17 _x3 _x37
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h5)
  have h11 : ¬ p false 2 5 := fun t => c20740 h t _x17 _x3 _x37
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c719 h h7 h10 _x37 t h12 h9
  have h14 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h3 t h5
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c715 h h7 h10 _x37 t h12 h15
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h18 : ¬ p false 0 4 := fun t => c4881 h t _x3 h17 h5
  have h19 : ¬ p true 2 4 := fun t => c20745 h t _x22 _x17 _x3 _x37
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c19026 h h17 _x3 t h20 _x17
  have h22 : ¬ p false 1 4 := fun t => c92 h _x3 h5 h20 t h0 _x17
  have h23 : ¬ p false 3 4 := fun t => c64 h h5 h17 h0 _x17 t h20
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c1825 h h18 h22 h23 h21 h6 t h8 h14)
  have h27 : ¬ p true 0 3 := fun t => c687 h h7 t _x37 h24 h12 h9
  have h28 : ¬ p true 1 2 := fun t => c467 h h7 h10 h25 t h12 h15
  have h29 : ¬ p false 0 5 := fun t => c18937 h _x17 h3 h5 h26 t
  have h30 : p true 1 6 := Classical.byContradiction (fun t => c1249 h _x22 h28 h1 t h27 h16 h13 h2)
  have h31 : p true 0 5 := Classical.byContradiction (fun t => c5 h h29 t)
  exact c473 h h31 h10 h25 h30 h9 h12
theorem c20747 (_x40 : p true 4 5) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c20746 h t _x17 _x3 _x37)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c19013 h h0 t h3 _x17 h5
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c20735 h t _x17 _x3 _x37
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h5)
  have h11 : ¬ p false 2 5 := fun t => c20740 h t _x17 _x3 _x37
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c719 h h7 h10 _x37 t h12 h9
  have h14 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h3 t h5
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c715 h h7 h10 _x37 t h12 h15
  have h17 : ¬ p true 1 6 := fun t => c421 h h10 h1 t h9 h12 _x40
  have h18 : ¬ p true 1 2 := fun t => c393 h h10 h1 t h9 h15 _x40
  exact c20582 h h9 h16 h18 h17 h13 h12 _x40 h7 h1 _x37
theorem c20748 (_x17 : p false 3 5) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c19013 h h0 t h6 _x17 h4
  have h8 : ¬ p false 2 6 := fun t => c20735 h t _x17 _x3 _x37
  have h9 : ¬ p false 2 5 := fun t => c20740 h t _x17 _x3 _x37
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c20746 h t _x17 _x3 _x37)
  have h12 : ¬ p true 4 5 := fun t => c20747 h t _x17 _x3 _x37
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c18952 h h0 t h13 h4 _x3
  have h15 : ¬ p false 1 4 := fun t => c19028 h _x17 t _x3 h13 h4
  have h16 : ¬ p false 0 4 := fun t => c19012 h h0 _x3 h2 t h13
  have h17 : ¬ p false 1 3 := fun t => c17154 h _x3 _x17 h13 h0 h10 h4 h8 h7 h16 t h11
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c8 h h17 t)
  exact c13066 h h7 h19 h3 h18 h14 h1 h12
theorem c20750 (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c328 h t h2 h3 h5 _x11 h0
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c18026 h t _x3 h2 h9
  have h11 : ¬ p false 2 5 := fun t => c332 h _x3 h2 t h0 _x11 h5
  have h12 : ¬ p false 3 5 := fun t => c20748 h t _x3 _x37
  have h13 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h5 t h2
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c18900 h h12 _x3 h11 h6 h10 _x13 t h2 _x11 h13)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c1768 h h10 _x13 _x16 t h6 h11 h12 h13)
  exact c19034 h h14 h15 h2 _x3 h5
theorem c20751 (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c328 h t h2 h3 h5 _x11 h0
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c18026 h t _x3 h2 h9
  have h11 : ¬ p false 3 5 := fun t => c20748 h t _x3 _x37
  have h12 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h5 t h2
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c20750 h t _x16 _x11 _x3 _x37)
  have h14 : ¬ p false 4 6 := fun t => c216 h _x3 h2 h13 t _x11 h9
  have h15 : ¬ p false 1 4 := fun t => c212 h _x3 h2 h13 t _x11 h5
  exact c8092 h h6 h12 h14 _x16 h10 _x3 _x11 h11 h2 h15 h5
theorem c20752 (_x13 : p false 2 4) (_x22 : p true 0 1) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 5 := fun t => c20748 h t _x3 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h6 t h4
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h4)
  have h10 : ¬ p true 1 6 := fun t => c547 h h9 _x22 t h8 h2 _x37
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c20751 h t h11 _x3 _x37)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h14 : ¬ p false 0 5 := fun t => c328 h t h4 h13 h6 h11 h0
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 1 3 := fun t => c10284 h h15 t
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h18 : ¬ p false 0 6 := fun t => c214 h t h4 _x13 h12 h17 h11
  have h19 : ¬ p false 1 4 := fun t => c212 h _x3 h4 _x13 t h11 h6
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  exact c515 h h20 _x22 h21 _x37 h2 h8
theorem c20753 (_x22 : p true 0 1) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 5 := fun t => c20748 h t _x3 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h7 t h5
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h5)
  have h11 : ¬ p true 1 6 := fun t => c547 h h10 _x22 t h9 h2 _x37
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 2 5 := fun t => c332 h _x3 h5 t h0 h12 h7
  have h14 : ¬ p false 0 5 := fun t => c328 h t h5 h3 h7 h12 h0
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 1 3 := fun t => c10284 h h15 t
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c18026 h t _x3 h5 h17
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c20751 h t h12 _x3 _x37)
  have h20 : ¬ p false 4 6 := fun t => c19030 h t _x3 h12 h5 h19
  have h21 : ¬ p false 2 4 := fun t => c20752 h t _x22 _x3 _x37
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c18900 h h1 _x3 h13 h14 h18 h21 t h5 h12 h8)
  have h23 : ¬ p false 2 6 := fun t => c220 h _x3 h5 t h12 h22 h19
  have h24 : ¬ p false 0 6 := fun t => c18947 h h22 t h5 h7 h19
  have h25 : p false 0 1 := Classical.byContradiction (fun t => c17286 h h13 h23 h24 h17 t)
  exact c12544 h h2 h13 h23 h10 h5 h25 h20
theorem c20754 (_x11 : p false 1 6) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 0 1 := fun t => c20753 h t _x3 _x37
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c4881 h t _x3 h4 h2
  have h6 : ¬ p false 3 5 := fun t => c20748 h t _x3 _x37
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h10 t h2
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h13 : ¬ p false 2 5 := fun t => c332 h _x3 h2 t h0 _x11 h10
  have h14 : ¬ p false 0 5 := fun t => c328 h t h2 h8 h10 _x11 h0
  have h15 : ¬ p false 4 6 := fun t => c19030 h t _x3 _x11 h2 _x16
  have h16 : ¬ p true 1 3 := fun t => c18107 h h2 h4 _x11 h7 _x3 h10 t h12 h13 _x16
  have h17 : ¬ p false 2 4 := fun t => c184 h h2 h4 _x11 h10 _x16 t
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c12544 h h7 h13 t h12 h2 h4 h15)
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c18900 h h6 _x3 h13 h14 h5 h17 t h2 _x11 h11)
  exact c17957 h h10 h4 h20 _x3 _x11 h13 h2 h19 h18
theorem c20755 (_x9 : p false 1 4) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 6 := fun t => c20754 h t _x16 _x3 _x37
  have h2 : ¬ p true 0 1 := fun t => c20753 h t _x3 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h7 : ¬ p false 4 5 := fun t => c68 h h5 h3 h0 t _x16 h6
  have h8 : ¬ p false 3 5 := fun t => c20748 h t _x3 _x37
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c86 h t h5 h6 _x16 _x9 h0
  have h12 : ¬ p false 4 6 := fun t => c19034 h _x9 t h5 _x3 h10
  have h13 : ¬ p false 2 5 := fun t => c100 h _x3 h5 t h0 _x9 _x16
  have h14 : ¬ p false 0 6 := fun t => c18947 h _x9 t h5 h10 _x16
  have h15 : ¬ p false 2 6 := fun t => c172 h h5 h3 _x9 _x16 h10 t
  exact c1870 h h11 h13 h8 h7 h14 h1 h15 h12
theorem c20756 (_x5 : ¬ p false 0 5) (_x13 : ¬ p false 2 4) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 5 := fun t => c20748 h t _x3 _x37
  have h2 : ¬ p false 1 4 := fun t => c20755 h t _x16 _x3 _x37
  have h3 : ¬ p true 1 3 := fun t => c13058 h h2 _x13 t h1
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h6 : ¬ p false 1 6 := fun t => c20754 h t _x16 _x3 _x37
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p true 0 1 := fun t => c20753 h t _x3 _x37
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c4881 h t _x3 h11 h9
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h15 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h16 t h9
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h9)
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h20 : ¬ p true 0 6 := fun t => c617 h t h19 h13 _x37 h5 h7
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h22 : ¬ p false 4 6 := fun t => c18624 h h20 _x16 h1 t h9
  have h23 : ¬ p false 2 5 := fun t => c286 h h21 h11 h0 t h14 h16
  have h24 : ¬ p false 2 6 := fun t => c17914 h _x5 h11 h17 h2 _x13 h22 h21 h12 _x16 h23 h4 t
  exact c12544 h h13 h23 h24 h18 h9 h11 h22
theorem c20757 (_x13 : ¬ p false 2 4) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 4 := fun t => c20755 h t _x16 _x3 _x37
  have h2 : ¬ p false 1 6 := fun t => c20754 h t _x16 _x3 _x37
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c20753 h t _x3 _x37
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c4881 h t _x3 h6 h4
  have h8 : ¬ p false 3 5 := fun t => c20748 h t _x3 _x37
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h11 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h12 t h4
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h4)
  have h15 : ¬ p true 1 3 := fun t => c13058 h h1 _x13 t h8
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c20756 h t _x13 _x16 _x3 _x37)
  have h18 : ¬ p false 2 6 := fun t => c18923 h h0 h12 _x3 h17 t
  have h19 : ¬ p false 0 6 := fun t => c18918 h h0 t h17 h12 h10
  have h20 : ¬ p false 2 5 := fun t => c18896 h h0 h17 _x3 h4 h16 t h10 h6
  have h21 : ¬ p false 4 6 := fun t => c14291 h h12 h7 h6 h2 _x3 h19 t _x13 h17 h13 h0 h18 h16
  exact c12544 h h9 h20 h18 h14 h4 h6 h21
theorem c20758 (_x16 : p false 3 4) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 1 := fun t => c20753 h t _x3 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c20748 h t _x3 _x37
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c20754 h t _x16 _x3 _x37
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 1 4 := fun t => c20755 h t _x16 _x3 _x37
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c20757 h t _x16 _x3 _x37)
  have h12 : ¬ p false 0 6 := fun t => c18958 h _x16 t h2 h11 h6
  have h13 : ¬ p false 0 5 := fun t => c18922 h h0 _x16 h11 _x3 t
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  exact c617 h h14 h15 h4 _x37 h10 h8
theorem c20759 (_x5 : ¬ p false 0 5) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p false 3 4 := fun t => c20758 h t _x3 _x37
  have h4 : ¬ p false 1 6 := fun t => c20751 h h3 t _x3 _x37
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c20753 h t _x3 _x37
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c4881 h t _x3 h9 h7
  have h11 : ¬ p false 3 5 := fun t => c20748 h t _x3 _x37
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h14 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c18982 h h1 _x3 h15 t h7
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h18 : ¬ p true 1 3 := fun t => c13092 h h0 h6 h16 h10 t h11 h13 _x5 h8
  have h19 : ¬ p true 0 6 := fun t => c617 h t h17 h12 _x37 h2 h5
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h18)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h22 : ¬ p false 2 5 := fun t => c286 h h21 h9 h1 t h13 h15
  exact c18044 h h16 _x5 h11 h21 _x9 h3 h10 _x3 h22 h20
theorem c20760 (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 4 := fun t => c20758 h t _x3 _x37
  have h2 : ¬ p false 1 6 := fun t => c20751 h h1 t _x3 _x37
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c20753 h t _x3 _x37
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c4881 h t _x3 h6 h4
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h10 t h4
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c20759 h t _x9 _x3 _x37)
  have h13 : ¬ p false 2 6 := fun t => c18923 h h0 h10 _x3 h12 t
  have h14 : ¬ p false 0 6 := fun t => c18918 h h0 t h12 h10 h8
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c1825 h h7 _x9 h1 t h14 h2 h13 h11)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c1835 h h7 _x9 t h1 h14 h2 h13 h11)
  exact c66 h _x3 h6 h0 h15 h16 h8
theorem c20761 (_x5 : p false 0 5) (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c18923 h h0 _x18 _x3 _x5 t
  have h2 : ¬ p false 0 6 := fun t => c18918 h h0 t _x5 _x18 _x12
  have h3 : ¬ p false 4 5 := fun t => c18919 h _x9 _x12 _x3 _x5 t
  have h4 : ¬ p false 2 4 := fun t => c118 h _x5 _x3 _x12 t _x9 h0
  exact c1820 h _x4 h4 _x16 h3 h2 _x11 h1 _x21
theorem c20762 (_x13 : ¬ p false 2 4) (_x27 : p true 0 6) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h2 t h4
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h7 : ¬ p true 0 1 := fun t => c20753 h t _x3 _x37
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c4881 h t _x3 h8 h4
  have h10 : ¬ p false 3 4 := fun t => c20758 h t _x3 _x37
  have h11 : ¬ p false 1 6 := fun t => c20751 h h10 t _x3 _x37
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c20760 h t _x3 _x37)
  have h13 : ¬ p false 0 5 := fun t => c20761 h t h12 h11 h10 h9 h6 h5 _x3 h2
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p false 4 6 := fun t => c19034 h h12 t h4 _x3 h2
  have h16 : ¬ p false 3 5 := fun t => c20748 h t _x3 _x37
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c1768 h h9 _x13 h10 h15 h13 t h16 h5)
  have h20 : ¬ p true 2 6 := fun t => c737 h _x27 h14 h17 _x37 h18 t
  have h21 : ¬ p false 2 6 := fun t => c288 h _x3 h8 h0 h19 t h2
  exact c15 h h21 h20
theorem c20763 (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 0 1 := fun t => c20753 h t _x3 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c4881 h t _x3 h5 h3
  have h7 : ¬ p false 3 5 := fun t => c20748 h t _x3 _x37
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h10 t h3
  have h12 : ¬ p false 3 4 := fun t => c20758 h t _x3 _x37
  have h13 : ¬ p false 1 6 := fun t => c20751 h h12 t _x3 _x37
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c20760 h t _x3 _x37)
  have h15 : ¬ p false 0 5 := fun t => c20761 h t h14 h13 h12 h6 h8 h11 _x3 h10
  have h16 : ¬ p true 1 3 := fun t => c13092 h h1 h2 h11 h6 t h7 h8 h15 h4
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h3)
  have h22 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h23 : ¬ p true 1 4 := fun t => c617 h h22 h17 h19 _x37 t h18
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c20762 h t h22 _x3 _x37)
  have h25 : ¬ p false 2 6 := fun t => c168 h _x3 h5 h14 h24 t h10
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c15 h h25 t)
  have h27 : ¬ p true 2 3 := fun t => c20721 h _x6 h7 h26 t h20 _x3 h3
  have h28 : ¬ p true 2 5 := fun t => c719 h h22 h21 _x37 h19 t h26
  have h29 : ¬ p true 2 4 := fun t => c737 h h22 h17 h19 _x37 t h26
  exact c19745 h h27 h28 h19 h20 h21 h2 h16 h29 h23 _x37
theorem c20764 (_x3 : p false 0 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c18982 h h0 _x3 h4 t h2
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c20729 h t _x3 _x37)
  have h7 : ¬ p false 3 5 := fun t => c20748 h t _x3 _x37
  have h8 : ¬ p true 0 1 := fun t => c20753 h t _x3 _x37
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c4881 h t _x3 h9 h2
  have h11 : ¬ p false 3 4 := fun t => c20758 h t _x3 _x37
  have h12 : ¬ p false 1 6 := fun t => c20751 h h11 t _x3 _x37
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c20760 h t _x3 _x37)
  have h14 : ¬ p false 4 6 := fun t => c19034 h h13 t h2 _x3 h4
  have h15 : ¬ p false 0 5 := fun t => c20761 h t h13 h12 h11 h10 h6 h5 _x3 h4
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c20763 h t _x3 _x37)
  have h17 : ¬ p false 2 4 := fun t => c166 h h16 h9 h13 t h6 h4
  have h18 : ¬ p false 2 5 := fun t => c286 h h16 h9 h0 t h6 h4
  exact c1768 h h10 h17 h11 h14 h15 h18 h7 h5
theorem c20765 (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p false 4 5 := fun t => c18893 h h1 _x20 t _x6 h3
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c19013 h h1 _x6 h9 t h3
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c697 h _x25 h7 h11 _x42 t _x34
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p false 2 5 := fun t => c330 h _x6 h3 t h1 h14 h9
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : ¬ p true 0 6 := fun t => c683 h t h7 _x37 _x34 h16 _x42
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c14718 h h16 h11 h17 h0 _x20 _x22 _x42 _x34 _x25 h7 t _x29)
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c1406 h _x22 t _x29 h0 h17 h12 h8 _x41)
  exact c15413 h h7 h11 h1 h3 h16 h5 h13 _x6 h18 _x37 h14 h19
theorem c20766 (_x21 : ¬ p false 5 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p true 1 3 := fun t => c10284 h h6 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 2 5 := fun t => c330 h _x6 h5 t h0 h8 h3
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c18947 h _x9 _x6 h5 h3 t
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h13 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h3 t h5
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c1768 h _x4 _x13 h11 t _x5 h9 h13 _x21)
  have h19 : ¬ p true 2 6 := fun t => c697 h h1 h16 h14 h17 t h12
  have h20 : ¬ p true 0 6 := fun t => c683 h t h16 _x37 h12 h10 h17
  have h21 : ¬ p false 2 3 := fun t => c202 h _x6 h5 t h8 _x9 h18
  have h22 : ¬ p false 4 5 := fun t => c18893 h h0 h18 t _x6 h5
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h25 : ¬ p true 4 6 := fun t => c677 h h1 h16 h23 h10 h17 t
  have h26 : ¬ p true 1 6 := fun t => c20480 h t h23 h20 h25 h10 h6 h19 h17 h16 h7 _x37
  have h27 : p true 0 1 := Classical.byContradiction (fun t => c20765 h t h25 h18 h17 h1 h7 h12 _x6 _x37)
  have h28 : ¬ p true 1 4 := fun t => c49 h h16 h27 t h12 h10 h14
  exact c20541 h h28 h26 h1 h27 h20 h19 h25 h24 h6 h14 h7 _x37
theorem c20767 (_x27 : ¬ p true 0 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 1 4 := fun t => c49 h h2 _x22 t _x34 _x35 _x38
  have h4 : ¬ p true 1 2 := fun t => c27 h _x26 _x22 t _x34 _x37 _x38
  have h5 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c20693 h t h3 h4 _x33 h2 _x26 _x40 _x27 h5 h6)
  have h8 : ¬ p true 2 6 := fun t => c697 h _x25 h2 _x38 h7 t _x34
  have h9 : ¬ p true 4 6 := fun t => c677 h _x25 h2 _x33 _x35 h7 t
  exact c1391 h h4 h5 h3 h0 _x27 h8 h6 h9
theorem c20768 (_x22 : p true 0 1) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h2 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : ¬ p true 1 2 := fun t => c27 h _x26 _x22 t _x34 _x37 _x38
  have h6 : ¬ p true 1 4 := fun t => c49 h h3 _x22 t _x34 _x35 _x38
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c20767 h t _x22 _x40 _x33 _x25 _x35 _x26 _x34 _x38 _x37)
  have h8 : ¬ p true 2 6 := fun t => c737 h h7 _x26 _x38 _x37 _x34 t
  have h9 : ¬ p true 5 6 := fun t => c707 h h7 _x25 _x34 _x33 _x38 t
  have h10 : ¬ p true 4 6 := fun t => c735 h h7 _x26 _x38 _x33 _x34 t
  exact c1387 h h5 h1 h6 h0 h8 h4 h10 h9
theorem c20769 (_x27 : p true 0 6) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 1 := fun t => c20768 h t _x40 _x33 _x25 _x35 _x26 _x34 _x38 _x37
  have h2 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h3 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c737 h _x27 _x26 _x38 _x37 _x34 t
  have h6 : ¬ p true 5 6 := fun t => c707 h _x27 _x25 _x34 _x33 _x38 t
  have h7 : ¬ p true 4 6 := fun t => c735 h _x27 _x26 _x38 _x33 _x34 t
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14771 h _x35 h5 h0 _x38 _x27 h1 h6 _x34 _x25 h4 t h2)
  exact c20483 h h8 _x33 h7 _x35 _x26 h5 h6 _x40 h4 h2 _x37
theorem c20770 (_x28 : ¬ p true 1 2) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c1405 h _x22 _x28 _x29 h0 _x27 _x36 h3 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c1406 h _x22 _x28 _x29 h0 _x27 _x36 h3 t)
  exact c677 h _x25 h2 _x33 _x35 h4 h5
theorem c20771 (_x36 : ¬ p true 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h2 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c20770 h t _x36 _x27 _x22 _x33 _x25 _x35 h1 _x37)
  have h6 : ¬ p true 1 4 := fun t => c123 h _x26 h3 _x37 t h5 _x35
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c1395 h _x22 h1 h6 h0 _x27 _x36 h4 t)
  exact c14718 h _x35 _x38 _x27 h0 _x20 _x22 h7 _x34 _x25 h3 h6 h1
theorem c20772 (_x36 : p true 2 6) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 6 := fun t => c20769 h t _x40 _x33 _x25 _x35 _x26 _x34 _x38 _x37
  have h2 : ¬ p true 0 1 := fun t => c20768 h t _x40 _x33 _x25 _x35 _x26 _x34 _x38 _x37
  have h3 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h4 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c727 h _x26 _x25 t _x36 _x33 _x38
  have h7 : ¬ p true 5 6 := fun t => c717 h _x26 _x25 _x37 _x33 _x36 t
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14593 h _x40 _x35 h3 h2 h0 _x34 h7 _x26 h1 h5 t _x37)
  exact c20490 h h8 h6 _x26 h1 _x35 _x33 h7 _x40 h5 h3 _x37
theorem c20773 (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p true 1 3 := fun t => c10284 h h6 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 2 5 := fun t => c330 h _x6 h5 t h0 h8 h3
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h12 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h3 t h5
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c20766 h t _x4 _x5 _x9 _x13 _x6 _x37)
  have h18 : ¬ p false 2 3 := fun t => c296 h h5 _x1 h0 h17 h3 t
  have h19 : ¬ p false 4 5 := fun t => c18946 h _x9 _x6 h17 t h5
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h22 : ¬ p true 0 1 := fun t => c20768 h t h21 h20 h16 h10 h6 h11 h13 _x37
  have h23 : ¬ p true 0 6 := fun t => c20769 h t h21 h20 h16 h10 h6 h11 h13 _x37
  have h24 : ¬ p true 2 6 := fun t => c20772 h t h21 h20 h16 h10 h6 h11 h13 _x37
  have h25 : p true 1 2 := Classical.byContradiction (fun t => c20770 h t h24 h23 h22 h20 h16 h10 h7 _x37)
  have h26 : ¬ p false 4 6 := fun t => c20771 h h24 t h23 h22 h20 h16 h10 h6 h11 h13 _x37
  have h27 : ¬ p true 1 4 := fun t => c123 h h6 h15 _x37 t h25 h10
  have h28 : p true 4 6 := Classical.byContradiction (fun t => c20 h h26 t)
  have h29 : p true 5 6 := Classical.byContradiction (fun t => c1395 h h22 h7 h27 h1 h23 h24 h2 t)
  exact c677 h h16 h15 h20 h10 h29 h28
theorem c20774 (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c20773 h t _x5 _x9 _x13 _x6 _x1 _x37)
  have h11 : ¬ p false 4 6 := fun t => c19004 h t h6 h4 h9 h10
  have h12 : ¬ p false 4 5 := fun t => c602 h _x6 h10 t h0 h9 h6
  have h13 : ¬ p false 2 6 := fun t => c222 h h10 h4 t h6 h9 _x9
  have h14 : ¬ p false 2 3 := fun t => c18966 h h6 _x9 _x6 h10 t
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  exact c679 h h7 h2 h18 h17 h15 h16
theorem c20775 (_x8 : p false 1 3) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x9 : p false 1 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 2 3 := fun t => c18918 h h0 _x6 _x5 h2 t
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h2 t h6
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p false 2 5 := fun t => c330 h _x6 h6 t h0 _x8 h2
  have h10 : ¬ p false 2 6 := fun t => c342 h _x5 h6 t h2 _x8 h0
  have h11 : ¬ p false 5 6 := fun t => c18917 h _x5 h2 h6 _x8 t
  have h12 : ¬ p false 4 5 := fun t => c618 h _x6 _x5 t _x9 _x8 h2
  have h13 : ¬ p false 4 6 := fun t => c19004 h t h2 h6 _x8 _x4
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  exact c3002 h h16 h18 h4 h15 h17 _x34 h8 _x37 h14
theorem c20776 (_x36 : p true 2 6) (_x8 : ¬ p false 1 3) (_x9 : p false 1 4) (_x34 : p true 2 4) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c11418 h _x17 t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 2 5 := fun t => c19537 h t h1 h2 h6 h4 _x34 _x36 _x37
  have h8 : ¬ p false 2 5 := fun t => c19544 h _x17 _x8 t h6 h3 _x1 _x34 _x36 _x9
  exact c14 h h8 h7
theorem c20777 (_x4 : p false 0 4) (_x5 : p false 0 5) (_x9 : p false 1 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h2 t h4
  have h6 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p false 1 3 := fun t => c20775 h t _x4 _x5 _x9 _x34 _x6 _x37
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h5 t h9)
  have h11 : ¬ p true 2 6 := fun t => c20776 h t h8 _x9 _x34 h5 _x1 _x37
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c464 h _x4 h4 h12 t h0 _x9
  have h14 : ¬ p false 2 5 := fun t => c470 h _x6 _x4 _x9 h0 t h12
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  exact c683 h h10 h7 _x37 _x34 h16 h15
theorem c20778 (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 2 3 := fun t => c18918 h h0 _x6 _x5 h2 t
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h2 t h5
  have h7 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h8 : ¬ p false 1 3 := fun t => c342 h _x5 h5 _x15 h2 t h0
  have h9 : ¬ p false 4 6 := fun t => c462 h _x5 h5 _x15 t _x9 h0
  have h10 : ¬ p false 4 5 := fun t => c18912 h _x9 _x6 _x15 t _x5
  exact c1633 h h7 h8 h3 h6 _x4 _x13 h10 h9
theorem c20779 (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h3 t h5
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c20774 h t _x9 _x13 _x6 _x1 _x37)
  have h11 : ¬ p false 0 4 := fun t => c20777 h t h10 _x9 h1 _x6 _x1 _x37
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p false 2 6 := fun t => c20778 h t h11 h10 _x9 _x13 _x6 _x37
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c20776 h h14 t _x9 h1 h6 _x1 _x37)
  have h16 : ¬ p true 5 6 := fun t => c697 h h12 h9 h7 t h14 h1
  have h17 : ¬ p false 5 6 := fun t => c18917 h h10 h3 h5 h15 t
  exact c21 h h17 h16
theorem c20780 (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : ¬ p true 5 6 := fun t => c697 h _x25 h2 _x38 t _x36 _x34
  have h5 : ¬ p true 0 6 := fun t => c719 h t _x25 _x37 _x38 _x35 _x36
  have h6 : ¬ p true 4 6 := fun t => c693 h _x25 h2 _x38 _x35 _x36 t
  exact c1403 h _x22 _x28 _x29 h0 h5 h3 h6 h4
theorem c20781 (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c1402 h _x22 _x28 _x29 h0 _x36 h3 t _x42)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c1405 h _x22 _x28 _x29 h0 t _x36 h3 _x42)
  exact c691 h h5 h2 _x38 _x35 _x34 h4
theorem c20782 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h2 t h4
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 1 4 := fun t => c20779 h t _x13 _x6 _x1 _x37
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h12 : ¬ p true 1 3 := fun t => c13058 h h9 _x13 t h5
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c330 h _x6 h4 t h0 h13 h2
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c49 h h8 t h10 h11 h15 h6
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h18 : ¬ p true 1 2 := fun t => c129 h h17 h8 h6 h15 t h10
  have h19 : ¬ p true 2 6 := fun t => c20780 h t h18 h17 h16 h15 h12 h11 h6 _x37
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c342 h t h4 h20 h2 h13 h0
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c20781 h t h19 h18 h16 h15 h12 h11 h6 _x37)
  have h23 : ¬ p true 0 6 := fun t => c683 h t h8 _x37 h11 h15 h22
  have h24 : ¬ p true 2 3 := fun t => c20770 h h18 h19 h23 h16 t h17 h15 h12 _x37
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h26 : ¬ p false 5 6 := fun t => c322 h _x6 h4 h25 h13 h0 t
  have h27 : ¬ p false 4 6 := fun t => c18007 h _x1 t h25 h21 h2 _x4 _x6 h14 h4 h13 h20
  exact c1778 h _x4 h9 _x13 h27 h21 h14 h5 h26
theorem c20783 (_x36 : ¬ p true 2 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h2 t h4
  have h6 : ¬ p false 1 4 := fun t => c20779 h t _x13 _x6 _x1 _x37
  have h7 : ¬ p true 1 3 := fun t => c13058 h h6 _x13 t h5
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c20782 h t _x13 _x6 _x1 _x37)
  have h10 : ¬ p false 4 5 := fun t => c602 h _x6 h9 t h0 h8 h2
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p false 4 6 := fun t => c19004 h t h2 h4 h8 h9
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h15 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h19 : ¬ p false 2 5 := fun t => c330 h _x6 h4 t h0 h8 h2
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h21 : ¬ p true 0 1 := fun t => c49 h h16 t h17 h18 h20 h14
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h23 : ¬ p false 0 5 := fun t => c342 h t h4 h22 h2 h8 h0
  have h24 : ¬ p true 1 2 := fun t => c15413 h h16 h14 h0 h4 h20 h11 h22 _x6 h17 _x37 h8 t
  have h25 : ¬ p false 3 4 := fun t => c18964 h t h22 h9 _x6 h8
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h27 : p false 5 6 := Classical.byContradiction (fun t => c17993 h h23 _x13 h6 h2 t h12 h25 _x6 h19 h4)
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c20781 h t _x36 h24 h21 h20 h7 h18 h14 _x37)
  have h29 : ¬ p false 2 3 := fun t => c296 h h4 _x1 h0 h27 h2 t
  have h30 : ¬ p true 2 3 := fun t => c673 h h26 h16 t h18 h13 h28
  exact c12 h h29 h30
theorem c20784 (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h3 t h5
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h11 : ¬ p false 1 4 := fun t => c20779 h t _x13 _x6 _x1 _x37
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c13058 h h11 _x13 t h6
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c330 h _x6 h5 t h0 h14 h3
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c20782 h t _x13 _x6 _x1 _x37)
  have h18 : ¬ p false 4 6 := fun t => c19004 h t h3 h5 h14 h17
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 0 6 := fun t => c691 h t h9 h7 h16 h10 h19
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c20783 h t _x13 _x6 _x1 _x37)
  have h22 : ¬ p true 1 6 := fun t => c839 h t h12 _x37 h7 h16 h21
  have h23 : ¬ p true 0 4 := fun t => c693 h t h9 h7 h16 h21 h19
  have h24 : ¬ p true 0 5 := fun t => c689 h t h9 _x37 h19 h21 h16
  have h25 : p true 1 2 := Classical.byContradiction (fun t => c894 h h4 h23 h24 h20 t h13 h1 h22)
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h27 : ¬ p true 5 6 := fun t => c787 h h12 h25 h21 t h7 _x37
  have h28 : ¬ p false 5 6 := fun t => c18917 h h26 h3 h5 h14 t
  exact c21 h h28 h27
theorem c20785 (_x8 : p false 1 3) (_x36 : p true 2 6) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c20784 h t _x6 _x1 _x37)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h3 t h5
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p false 2 5 := fun t => c330 h _x6 h5 t h0 _x8 h3
  have h11 : ¬ p false 0 4 := fun t => c18965 h h3 _x6 t _x8 h1
  have h12 : ¬ p false 4 6 := fun t => c164 h h5 _x1 _x8 h3 t h1
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  exact c693 h h14 h9 h7 h13 _x36 h15
theorem c20786 (_x30 : p true 1 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x16 : ¬ p false 3 4) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c11418 h _x17 t _x29)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 0 4 := fun t => c253 h h3 t _x30 _x29 _x33 _x36
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c18970 h h0 t h6 _x13 _x6
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p false 4 5 := fun t => c19772 h _x6 _x16 h2 t h6 _x3 h7 _x17 _x13
  have h10 : ¬ p true 4 5 := fun t => c551 h h3 h4 _x29 _x30 t h8
  exact c19 h h9 h10
theorem c20787 (_x36 : p true 2 6) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c20784 h t _x6 _x1 _x37)
  have h4 : ¬ p false 3 4 := fun t => c18958 h t _x6 _x1 h3 h2
  have h5 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h2 t h6
  have h8 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p false 1 3 := fun t => c20785 h t _x36 _x6 _x1 _x37
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h11
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h7 t h11)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : ¬ p false 2 3 := fun t => c18918 h h0 _x6 h14 h2 t
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c20786 h t h16 h11 _x36 h4 h3 h7 _x6 h8
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c19648 h _x6 t h4 h10 h15 h8 h6 h14 h3 h18)
  have h20 : ¬ p false 4 5 := fun t => c446 h _x6 h6 h3 t h0 h19
  have h21 : ¬ p false 2 5 := fun t => c496 h _x6 h14 t h3 h18 h19
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  exact c687 h h13 h9 _x37 h22 h23 _x36
theorem c20788 (_x29 : p true 1 3) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h3 t h5
  have h7 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h6 t _x29)
  have h11 : ¬ p false 1 4 := fun t => c20388 h _x13 t _x15 _x29 h3
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : ¬ p false 2 3 := fun t => c18918 h h0 _x6 h12 h3 t
  have h15 : ¬ p false 1 3 := fun t => c342 h h12 h5 _x15 h3 t h0
  have h16 : ¬ p false 4 6 := fun t => c18928 h h0 t _x6 _x13 h12
  have h17 : ¬ p true 5 6 := fun t => c551 h h10 h8 _x29 h13 h1 t
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c1634 h h7 h15 h14 h6 t h11 _x19 h16)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  exact c18970 h h0 h19 h18 _x13 _x6
theorem c20789 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c19013 h h0 _x6 h6 t h4
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c20784 h t _x6 _x1 _x37)
  have h10 : ¬ p false 3 4 := fun t => c18958 h t _x6 _x1 h9 h6
  have h11 : ¬ p true 2 6 := fun t => c20787 h t _x6 _x1 _x37
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c410 h _x6 _x1 h0 t h9 h12
  have h14 : ¬ p true 1 3 := fun t => c20788 h t h13 h12 h9 _x6 _x37
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c330 h _x6 h4 t h0 h15 h6
  have h17 : ¬ p false 0 4 := fun t => c18965 h h6 _x6 t h15 h9
  have h18 : ¬ p false 4 6 := fun t => c164 h h4 _x1 h15 h6 t h9
  have h19 : ¬ p false 1 4 := fun t => c210 h _x6 h4 h9 t h15 h6
  have h20 : ¬ p false 0 5 := fun t => c342 h t h4 h12 h6 h15 h0
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c1773 h h17 h19 h10 h18 h20 h16 h7 t)
  have h27 : ¬ p true 1 2 := fun t => c129 h h22 h2 h8 h21 t h24
  have h28 : ¬ p false 2 3 := fun t => c296 h h4 _x1 h0 h26 h6 t
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c12 h h28 t)
  have h30 : ¬ p true 0 1 := fun t => c51 h h25 t h24 _x37 h29 h21
  have h31 : ¬ p true 0 6 := fun t => c731 h t h25 h21 h29 _x37 h23
  exact c20770 h h27 h11 h31 h30 h29 h22 h21 h14 _x37
theorem c20790 (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h8 : ¬ p false 3 5 := fun t => c292 h h6 _x1 h0 t h4 h2
  have h9 : ¬ p true 1 3 := fun t => c6727 h h8 h7 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c342 h t h6 h2 h4 h10 h0
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h15 : ¬ p true 2 5 := fun t => c731 h h14 h12 t _x33 _x37 _x41
  have h16 : ¬ p true 2 4 := fun t => c735 h h14 h12 h13 _x33 t _x41
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1198 h t h9 h1 _x32 h5 h16 h15 _x36)
  have h19 : ¬ p false 5 6 := fun t => c284 h h6 _x1 h10 h4 t h17
  have h20 : ¬ p true 5 6 := fun t => c515 h h14 h18 _x30 _x37 h13 t
  exact c21 h h19 h20
theorem c20791 (_x30 : p true 1 4) (_x13 : p false 2 4) (_x36 : ¬ p true 2 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h5 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 3 5 := fun t => c292 h h6 _x1 h0 t h3 h7
  have h9 : ¬ p true 1 3 := fun t => c6727 h h8 h4 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c162 h t _x1 h10 h3 h7 _x13
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p false 4 5 := fun t => c818 h h0 h10 h3 h7 _x13 t
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p false 4 6 := fun t => c164 h h6 _x1 h10 h3 t _x13
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h19 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c575 h h18 h20 h17 h14 _x30 t
  have h22 : ¬ p true 2 3 := fun t => c20790 h t h21 _x30 h16 _x36 _x1 _x37
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 5 6 := fun t => c296 h h6 _x1 h0 t h3 h23
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h26 : ¬ p true 0 1 := fun t => c515 h h18 t _x30 _x37 h17 h25
  have h27 : ¬ p true 2 4 := fun t => c13812 h h17 h22 h25 h1 h16 h20 h26 h12 t h21 h18 h9
  exact c1200 h h26 h9 h1 h21 h5 h22 h27 _x36
theorem c20792 (_x13 : p false 2 4) (_x36 : ¬ p true 2 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h8 : ¬ p false 3 5 := fun t => c292 h h6 _x1 h0 t h4 h2
  have h9 : ¬ p true 1 3 := fun t => c6727 h h8 h7 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c342 h t h6 h2 h4 h10 h0
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h15 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p false 4 6 := fun t => c164 h h6 _x1 h10 h4 t _x13
  have h18 : ¬ p false 4 5 := fun t => c818 h h0 h10 h4 h2 _x13 t
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h21 : ¬ p true 1 4 := fun t => c20791 h t _x13 _x36 _x1 _x37
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c19786 h h5 h16 h19 h9 h14 h13 t h20 _x36 h21)
  have h23 : ¬ p true 2 5 := fun t => c691 h h14 h16 h13 t h22 h19
  have h24 : ¬ p true 2 3 := fun t => c735 h h14 h12 h13 t h22 h19
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c1189 h h9 h21 h1 t h5 h24 h23 _x36)
  have h26 : p true 0 1 := Classical.byContradiction (fun t => c1209 h t h9 h21 h1 h5 h24 h23 _x36)
  exact c543 h h12 h26 h25 h19 _x37 h13
theorem c20793 (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 2 4 := fun t => c20792 h t _x36 _x1 _x37
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h11 : ¬ p false 3 5 := fun t => c292 h h9 _x1 h0 t h7 h5
  have h12 : ¬ p true 1 3 := fun t => c6727 h h11 h10 t
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c342 h t h9 h5 h7 h13 h0
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h18 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h21 : ¬ p false 5 6 := fun t => c296 h h9 _x1 h0 t h7 h20
  have h22 : ¬ p false 4 6 := fun t => c176 h h9 _x1 h2 t h7 h20
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h22 t)
  have h25 : ¬ p true 2 5 := fun t => c683 h h17 h19 _x37 h4 t h23
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c1189 h h12 _x30 h1 t h8 _x33 h25 _x36)
  have h27 : p true 0 1 := Classical.byContradiction (fun t => c1209 h t h12 _x30 h1 h8 _x33 h25 _x36)
  exact c543 h h15 h27 h26 h24 _x37 h16
theorem c20794 (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 2 4 := fun t => c20792 h t _x36 _x1 _x37
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h10 : ¬ p false 3 5 := fun t => c292 h h8 _x1 h0 t h6 h4
  have h11 : ¬ p true 1 3 := fun t => c6727 h h10 h9 t
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c342 h t h8 h4 h6 h12 h0
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h18 : ¬ p false 0 4 := fun t => c222 h t h8 h4 h6 h12 h17
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c20793 h t _x30 _x36 _x1 _x37)
  have h21 : ¬ p true 4 6 := fun t => c735 h h16 h14 h15 h20 h3 t
  have h22 : ¬ p true 5 6 := fun t => c707 h h16 h19 h3 h20 h15 t
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c1387 h t h11 _x30 h1 _x36 h5 h21 h22)
  have h24 : p true 0 1 := Classical.byContradiction (fun t => c1392 h t h11 _x30 h1 _x36 h5 h21 h22)
  exact c27 h h14 h24 h23 h3 _x37 h15
theorem c20795 (_x33 : p true 2 3) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x27 : p true 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 5 := fun t => c342 h t h5 h1 h3 h6 h0
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c735 h _x27 h8 _x38 _x33 _x34 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c19004 h h10 h3 h5 h6 t
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c131 h h8 h12 _x30 t _x33 _x38
  have h14 : ¬ p true 5 6 := fun t => c707 h _x27 h12 _x34 _x33 _x38 t
  exact c20415 h _x33 h13 h8 h14 _x27 _x36 _x34 _x38 _x30 _x29 h2
theorem c20796 (_x36 : ¬ p true 2 6) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p false 3 5 := fun t => c292 h h7 _x1 h0 t h9 h10
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c6727 h h11 h2 t
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c342 h t h7 h10 h9 h14 h0
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p false 2 4 := fun t => c20792 h t _x36 _x1 _x37
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c20794 h t _x36 _x1 _x37)
  have h20 : ¬ p true 1 6 := fun t => c617 h h3 h16 h12 _x37 h19 t
  have h21 : ¬ p true 2 3 := fun t => c20795 h t h19 h18 h13 h12 _x36 h3 _x37
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : ¬ p false 5 6 := fun t => c296 h h7 _x1 h0 t h9 h22
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h25 : ¬ p true 0 1 := fun t => c515 h h3 t h19 _x37 h12 h24
  have h26 : ¬ p true 2 5 := fun t => c683 h h3 h5 _x37 h18 t h24
  exact c1199 h h25 h13 h1 h20 h6 h21 h26 _x36
theorem c20797 (_x34 : p true 2 4) (_x38 : p true 3 5) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c296 h h4 _x1 h0 t h2 _x12
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h8 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c695 h h9 h11 _x38 t _x34 h7
  have h13 : ¬ p true 2 5 := fun t => c19537 h t h9 _x38 h4 h11 _x34 h7 _x37
  have h14 : ¬ p true 0 4 := fun t => c697 h t h11 _x38 h6 h7 _x34
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  exact c18831 h h14 h16 _x12 _x8 h15
theorem c20798 (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 1 := fun t => c515 h _x27 t _x30 _x37 _x38 _x42
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c1201 h h1 _x29 h0 t h6 _x33 _x34 _x35)
  have h9 : ¬ p true 0 4 := fun t => c577 h t h5 _x38 _x42 h8 _x30
  have h10 : ¬ p true 4 5 := fun t => c575 h _x27 h5 _x38 t _x30 h8
  have h11 : ¬ p false 4 5 := fun t => c18831 h h9 h7 h2 h3 t
  exact c19 h h11 h10
theorem c20799 (_x38 : p true 3 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 5 6 := fun t => c296 h h4 _x1 h0 t h2 h5
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h10 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c20797 h t _x38 h5 h8 _x1 _x37
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c164 h h4 _x1 h8 h2 t h15
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c20798 h t h14 _x38 h7 _x33 _x30 _x29 h11 _x37)
  have h19 : ¬ p true 0 4 := fun t => c719 h h11 t _x37 _x38 h18 h9
  have h20 : ¬ p true 4 5 := fun t => c687 h h11 h13 _x37 t h18 h9
  have h21 : ¬ p true 0 5 := fun t => c689 h t h13 _x37 h17 h9 h18
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  exact c20328 h h24 h23 h4 _x1 h22 h8 h15
theorem c20800 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c296 h h4 _x1 h0 t h2 _x12
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h8 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p false 4 5 := fun t => c44 h h4 _x1 _x8 _x17 t _x13
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p false 0 5 := fun t => c20288 h h4 t h12 _x12 _x1 _x17 h11 h9 _x8 _x13 _x37
  have h15 : ¬ p true 2 5 := fun t => c687 h h9 h11 _x37 h13 t h7
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : ¬ p true 1 6 := fun t => c565 h h16 h11 _x37 _x30 t h6
  have h19 : ¬ p false 1 6 := fun t => c304 h h4 _x1 t h2 _x17 h17
  exact c11 h h19 h18
theorem c20801 (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h8 : ¬ p false 5 6 := fun t => c296 h h4 _x1 h0 t h2 _x12
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c20800 h t _x17 _x12 _x30 _x8 _x1 _x37
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c685 h t h6 _x37 h11 h7 h9
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c18937 h _x17 h2 h4 t h13
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c683 h h17 h6 _x37 h11 t h9
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 2 6 := fun t => c292 h h4 _x1 h0 _x17 h2 t
  have h21 : ¬ p false 0 4 := fun t => c19961 h h15 _x12 h6 h4 _x19 h19 h9 _x1 t h17 _x30 _x37
  exact c20011 h _x12 h13 _x30 h20 h4 _x17 _x1 _x8 h21 _x19 h19 h17 h11
theorem c20802 (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h3 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h12 : ¬ p false 5 6 := fun t => c296 h h8 _x1 h0 t h10 h11
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c20799 h t _x33 _x30 _x29 _x1 _x37
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c292 h h8 _x1 h0 h15 h10 t
  have h17 : ¬ p false 2 4 := fun t => c20800 h t h15 h11 _x30 h1 _x1 _x37
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 0 5 := fun t => c685 h t h6 _x37 h18 h2 h13
  have h20 : ¬ p true 2 5 := fun t => c683 h h4 h6 _x37 h18 t h13
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c20801 h t h15 h11 _x30 h1 _x1 _x37)
  have h24 : ¬ p false 1 4 := fun t => c82 h h21 h8 h11 h1 t h23
  have h25 : ¬ p false 0 4 := fun t => c36 h t _x1 h1 h11 h22 h23
  have h26 : ¬ p false 3 4 := fun t => c18933 h h21 t h8 h1 h23
  exact c20036 h h3 h12 h17 _x1 h16 h15 h24 h26 h25 h8 h22
theorem c20803 (_x11 : p false 1 6) (_x17 : p false 3 5) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 2 6 := fun t => c292 h h4 _x1 h0 _x17 h2 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h7 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p false 0 5 := fun t => c18937 h _x17 h2 h4 _x11 t
  have h10 : ¬ p false 2 5 := fun t => c304 h h4 _x1 _x11 h2 _x17 t
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : ¬ p true 4 5 := fun t => c741 h h8 h11 t _x37 _x33 h6
  have h14 : ¬ p true 4 6 := fun t => c731 h h8 h11 h12 _x33 _x37 t
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  exact c9134 h h2 h9 h7 _x1 _x17 h10 h5 _x11 h0 h15 h16
theorem c20804 (_x17 : p false 3 5) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h2 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c20803 h t _x17 _x33 _x1 _x37
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c241 h t h5 _x33 h1 h9 _x30
  have h11 : ¬ p true 2 4 := fun t => c239 h h3 h5 _x33 t _x30 h9
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : ¬ p false 4 6 := fun t => c528 h h12 _x1 h0 _x17 h7 t
  have h15 : ¬ p false 0 5 := fun t => c18938 h h13 t _x8 h12 _x17
  have h16 : ¬ p false 2 5 := fun t => c42 h h12 _x1 _x8 _x17 t h13
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  exact c731 h h3 h18 h19 _x33 _x37 h17
theorem c20805 (_x26 : p true 0 5) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 5 := fun t => c20804 h t _x33 _x30 _x8 _x1 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h4 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h7 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p true 4 5 := fun t => c741 h h5 _x26 t _x37 _x33 h3
  have h12 : ¬ p true 2 4 := fun t => c737 h h5 _x26 h2 _x37 t h3
  have h13 : ¬ p true 1 6 := fun t => c617 h h5 _x26 h2 _x37 _x30 t
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : ¬ p false 2 6 := fun t => c818 h h0 _x8 h10 t h15 h14
  have h18 : ¬ p false 4 6 := fun t => c164 h h8 _x1 _x8 h10 t h15
  have h19 : ¬ p false 3 4 := fun t => c184 h h8 _x1 h16 h10 t h15
  exact c17018 h h15 h16 h19 h18 h10 h4 h6 h14 h0 h17 _x8
theorem c20806 (_x16 : p false 3 4) (_x11 : p false 1 6) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c18917 h _x5 h4 h2 _x8 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h7 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p false 4 5 := fun t => c538 h _x5 _x1 _x11 h4 _x16 t
  have h10 : ¬ p false 0 4 := fun t => c600 h _x5 t _x16 h4 _x11 h0
  have h11 : ¬ p true 0 4 := fun t => c18409 h h8 _x11 _x8 t h5 h4 _x5 h2 _x17 _x37 h6 h9
  exact c4 h h10 h11
theorem c20807 (_x11 : p false 1 6) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c18917 h _x5 h4 h2 _x8 t
  have h6 : ¬ p false 2 6 := fun t => c342 h _x5 h2 t h4 _x8 h0
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h8 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h11 : ¬ p false 2 3 := fun t => c328 h _x5 h2 t h4 _x11 h0
  have h12 : ¬ p false 3 4 := fun t => c20806 h t _x11 _x5 _x17 _x8 _x1 _x37
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c1718 h h10 h11 h12 _x17 h8 h6 t h5)
  have h14 : ¬ p false 0 4 := fun t => c608 h _x5 t h13 h4 _x8 h0
  have h15 : ¬ p false 4 5 := fun t => c510 h _x5 _x1 _x8 h4 h13 t
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  exact c18409 h h9 _x11 _x8 h16 h5 h4 _x5 h2 _x17 _x37 h7 h15
theorem c20808 (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h3 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c20802 h t _x30 _x29 _x1 _x37)
  have h12 : ¬ p false 3 5 := fun t => c20804 h t h11 _x30 h1 _x1 _x37
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c20805 h t h11 _x30 h1 _x1 _x37
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c18917 h h15 h10 h8 h1 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p false 1 6 := fun t => c20807 h t h15 h12 h1 _x1 _x37
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : ¬ p true 0 4 := fun t => c241 h t h6 h11 h2 h19 _x30
  have h21 : ¬ p true 2 4 := fun t => c827 h h19 _x30 t h11 h13 h17
  have h22 : ¬ p true 4 5 := fun t => c575 h h4 h6 h13 t _x30 h19
  have h23 : ¬ p true 2 5 := fun t => c839 h h19 _x30 _x37 h13 t h2
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h28 : ¬ p false 3 4 := fun t => c19000 h t h15 h24 h27 h1
  have h29 : ¬ p false 2 3 := fun t => c84 h h24 h8 t h1 h0 h26
  exact c20327 h h16 h28 h15 h29 h12 h26 h5 h8 _x1 h24 h25
theorem c20809 (_x17 : p false 3 5) (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x5 : p false 0 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c18917 h _x5 h4 h2 h0 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c20808 h t _x29 _x1 _x37
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h10 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c19513 h t h11 _x17 h0 h2 h9 h8 _x37)
  have h15 : ¬ p false 2 4 := fun t => c90 h _x5 h2 t h8 h0 _x17
  have h16 : ¬ p true 4 5 := fun t => c681 h h14 h13 _x33 h9 h6 t
  have h17 : ¬ p true 2 5 := fun t => c715 h h11 h14 _x37 _x33 t h6
  have h18 : ¬ p true 1 2 := fun t => c261 h h11 h14 _x37 _x33 t _x32
  have h19 : ¬ p true 0 1 := fun t => c179 h h14 t _x32 h9 _x33 _x37
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c1361 h h19 h18 _x29 h7 _x26 h17 t h16)
  exact c697 h h14 h13 h21 h6 h9 h20
theorem c20810 (_x12 : p false 2 3) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 4 := fun t => c20808 h t _x29 _x1 _x37
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h5 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c20797 h t _x38 _x12 h3 _x1 _x37
  have h10 : ¬ p false 4 5 := fun t => c82 h _x5 h8 _x12 h3 h2 t
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : ¬ p false 0 4 := fun t => c136 h _x5 t h11 _x12 h3 h0
  have h14 : ¬ p true 0 4 := fun t => c725 h h6 t h12 _x38 _x33 h4
  exact c4 h h13 h14
theorem c20811 (_x16 : p false 3 4) (_x5 : p false 0 5) (_x33 : p true 2 3) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c18917 h _x5 h4 h2 _x8 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 4 5 := fun t => c18933 h _x5 _x16 h2 _x8 t
  have h10 : ¬ p false 2 4 := fun t => c94 h _x5 h2 t _x16 _x8 h0
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  exact c671 h _x27 h8 _x33 h12 h11 h6
theorem c20812 (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 3 4 := fun t => c20811 h t _x5 _x33 h2 h1 _x37
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c18917 h _x5 h7 h5 h2 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c20808 h t _x29 _x1 _x37
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : ¬ p false 4 6 := fun t => c17823 h h7 h11 h9 h1 t h13 _x1 h5 h2
  have h15 : ¬ p false 2 3 := fun t => c20810 h t h13 _x5 _x33 _x29 _x1 _x37
  have h16 : ¬ p false 1 6 := fun t => c20807 h t _x5 _x17 h2 _x1 _x37
  exact c1719 h h12 h15 h3 _x17 h0 h16 h14 h8
theorem c20813 (_x5 : p false 0 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 4 := fun t => c20808 h t _x29 _x1 _x37
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h4 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c18917 h _x5 h9 h7 h2 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c20812 h t _x5 _x33 _x29 _x1 _x37)
  have h13 : ¬ p false 1 6 := fun t => c20803 h t h12 _x33 _x1 _x37
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c19513 h t h5 h12 h2 h7 h3 h1 _x37)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : ¬ p true 0 5 := fun t => c717 h t h14 _x37 _x33 h3 h11
  exact c20809 h h12 h15 h16 _x5 _x33 _x29 _x1 _x37
theorem c20814 (_x17 : p false 3 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h2 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p false 0 5 := fun t => c20813 h t _x33 _x29 _x1 _x37
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c741 h h3 h5 t _x37 _x33 h1
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c20808 h t _x29 _x1 _x37
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h12 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c292 h h13 _x1 h0 _x17 h15 t
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c19513 h t h3 _x17 h10 h13 h1 h9 _x37)
  have h18 : ¬ p false 2 4 := fun t => c44 h h13 _x1 h10 _x17 h7 t
  have h19 : ¬ p false 2 3 := fun t => c56 h h13 _x1 h9 h7 _x17 t
  have h20 : ¬ p false 0 4 := fun t => c18992 h t _x17 h10 h7 h13
  have h21 : ¬ p true 5 6 := fun t => c717 h h5 h17 _x37 _x33 h1 t
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c912 h h11 h20 h4 h2 h19 h18 t h16)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  exact c284 h h13 _x1 h10 h15 h23 h22
theorem c20815 (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h3 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h6 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c20813 h t _x33 _x29 _x1 _x37
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c741 h h4 h11 t _x37 _x33 h2
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c20814 h t _x33 _x29 _x1 _x37
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c737 h h4 h11 h15 _x37 t h2
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c164 h h7 _x1 h1 h9 t h17
  have h19 : ¬ p false 5 6 := fun t => c18988 h h9 t h13 h17 h1
  have h20 : ¬ p false 2 6 := fun t => c818 h h0 h1 h9 t h17 h13
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h22 : ¬ p true 0 4 := fun t => c727 h h11 t h21 h2 _x33 h15
  have h23 : ¬ p true 2 5 := fun t => c731 h h4 h11 t _x33 _x37 h21
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c18726 h h20 h3 h11 t h18 h19 h24 _x1 h14 h5 h13)
  exact c40 h h7 _x1 h1 h26 h13 h25
theorem c20816 (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 1 4 := fun t => c20808 h t _x29 _x1 _x37
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c20815 h t _x29 _x1 _x37
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c176 h h3 _x1 h5 t h7 h9
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p false 5 6 := fun t => c296 h h3 _x1 h0 t h7 h9
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h16 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 2 4 := fun t => c685 h _x26 h17 _x37 t h15 h13
  have h19 : ¬ p true 2 5 := fun t => c689 h _x26 h17 _x37 h11 h15 t
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c1191 h _x29 h4 h1 t h2 h8 h18 h19)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1211 h t _x29 h4 h1 h2 h8 h18 h19)
  have h23 : ¬ p true 3 5 := fun t => c543 h _x26 h22 h21 h11 _x37 t
  have h24 : ¬ p true 4 5 := fun t => c549 h h17 h22 h21 h13 t _x37
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h23)
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h24)
  exact c44 h h3 _x1 h14 h25 h26 h20
theorem c20817 (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h3 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p true 1 4 := fun t => c20808 h t _x29 _x1 _x37
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p true 2 3 := fun t => c20815 h t _x29 _x1 _x37
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c296 h h8 _x1 h0 t h10 h15
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c20816 h t _x29 _x1 _x37
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 2 6 := fun t => c342 h h19 h8 t h10 h11 h0
  have h21 : ¬ p false 1 6 := fun t => c328 h h19 h8 h15 h10 t h0
  have h22 : ¬ p false 4 5 := fun t => c82 h h19 h8 h15 h11 h13 t
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h25 : ¬ p true 2 5 := fun t => c687 h h4 h6 _x37 h24 t h2
  have h26 : ¬ p true 0 1 := fun t => c549 h h6 t h23 h17 h24 _x37
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h25)
  have h28 : p true 2 4 := Classical.byContradiction (fun t => c1211 h h26 _x29 h12 h1 h7 h14 t h25)
  have h29 : ¬ p false 0 4 := fun t => c132 h h19 t h13 h11 h15 h27
  have h30 : ¬ p true 3 5 := fun t => c695 h h4 h6 t h24 h28 h2
  have h31 : ¬ p false 3 5 := fun t => c20010 h h16 h15 h27 h19 h20 h8 t _x1 h11 h29 h22
  exact c17 h h31 h30
theorem c20820 (_x19 : p false 4 5) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c296 h h4 _x1 h0 t h2 _x12
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c20817 h t _x1 _x37)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h10 h7)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p false 3 4 := fun t => c18939 h _x12 t h9 _x19 _x1
  have h16 : ¬ p false 1 4 := fun t => c56 h h4 _x1 t _x19 h11 _x12
  have h17 : ¬ p true 1 4 := fun t => c16773 h h6 h3 h14 h15 h10 t h7 h12
  exact c9 h h16 h17
theorem c20821 (_x12 : p false 2 3) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c20817 h t _x1 _x37)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h8 h5)
  have h10 : ¬ p false 1 6 := fun t => c18937 h h9 h2 h4 t h7
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h14 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p false 5 6 := fun t => c296 h h4 _x1 h0 t h2 _x12
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p false 4 5 := fun t => c20820 h t _x12 _x1 _x37
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c687 h h13 h15 _x37 h19 t h12
  have h21 : ¬ p true 1 4 := fun t => c551 h h13 h15 h5 t h19 h17
  have h22 : ¬ p true 0 4 := fun t => c561 h t h15 h5 h11 h17 h19
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  exact c18905 h h0 h24 h10 h25 _x1 _x12 h7 h23 h8
theorem c20824 (_x30 : p true 1 4) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 3 := fun t => c20821 h t _x1 _x37
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c20817 h t _x1 _x37)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h10 h7)
  have h12 : ¬ p false 1 6 := fun t => c18937 h h11 h4 h6 t h9
  have h13 : ¬ p false 2 6 := fun t => c292 h h6 _x1 h0 h11 h4 t
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h15 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h16 : ¬ p true 2 4 := fun t => c18613 h h15 _x30 h14 h7 t
  have h17 : ¬ p false 1 3 := fun t => c20804 h h11 h2 _x30 t _x1 _x37
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : ¬ p false 3 4 := fun t => c18931 h t _x1 h11 h18 h9
  exact c6756 h h12 h1 h15 h17 h18 h13 _x1 h6 h0 h19 h10
theorem c20825 (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c20789 h t _x1 _x37
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c20796 h t _x1 _x37)
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c20817 h t _x1 _x37)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h10
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h7 h10)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : ¬ p false 2 6 := fun t => c292 h h4 _x1 h0 h12 h6 t
  have h15 : ¬ p false 1 6 := fun t => c18937 h h12 h6 h4 t h13
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p false 2 3 := fun t => c20821 h t _x1 _x37
  have h18 : ¬ p true 1 4 := fun t => c20824 h t _x1 _x37
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c18932 h h12 t h19 h4 h13
  have h21 : ¬ p false 4 6 := fun t => c522 h h13 _x1 h19 t h6 h12
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c1736 h h1 t h17 h20 h7 h15 h14 h21)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c19513 h t h8 h12 h22 h4 h9 h19 _x37)
  have h24 : ¬ p false 2 4 := fun t => c90 h h13 h4 t h19 h22 h12
  have h25 : ¬ p true 2 4 := fun t => c233 h h23 h2 h10 h16 h9 t
  exact c13 h h24 h25
theorem c20826 (_x29 : p true 1 3) (_x6 : ¬ p false 0 6) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : ¬ p false 1 6 := fun t => c18937 h h9 h7 h5 t h10
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c257 h h0 h2 t _x33 _x29 h12
  have h14 : ¬ p true 2 6 := fun t => c179 h h2 h3 h12 t _x33 _x37
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  exact c20388 h h15 _x9 h16 _x29 h7
theorem c20827 (_x17 : p false 3 5) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 1 3 := fun t => c20826 h t _x6 _x33 _x9 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h11 : ¬ p true 2 6 := fun t => c179 h h10 h9 _x32 t _x33 _x37
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c342 h t h7 h12 h5 h3 h0
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h16 : ¬ p true 1 2 := fun t => c261 h h15 h10 _x37 _x33 t _x32
  have h17 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c20730 h h18 _x32 h14 h12 _x17 t _x37
  have h20 : ¬ p false 2 4 := fun t => c832 h h0 _x9 t h12 h5 _x17
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 1 4 := fun t => c239 h h15 h18 _x33 h21 t _x32
  have h23 : ¬ p true 4 6 := fun t => c187 h h18 h9 _x32 t h21 _x33
  exact c1387 h h16 h2 h22 h1 h11 h4 h23 h19
theorem c20828 (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 1 3 := fun t => c20826 h t _x6 _x33 _x9 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h8 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p true 1 2 := fun t => c261 h h4 h6 _x37 _x33 t _x32
  have h13 : ¬ p true 2 6 := fun t => c179 h h6 h7 _x32 t _x33 _x37
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c342 h t h9 h14 h11 h3 h0
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p false 3 5 := fun t => c20827 h t _x32 _x6 _x33 _x9 _x37
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c617 h h4 h16 h18 _x37 t _x32
  have h20 : ¬ p true 4 6 := fun t => c543 h h16 h7 _x32 t _x37 h18
  have h21 : ¬ p true 5 6 := fun t => c547 h h6 h7 _x32 t h18 _x37
  exact c1387 h h12 h2 h19 h1 h13 h10 h20 h21
theorem c20829 (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c1387 h t _x29 _x30 h0 _x36 h5 _x41 _x42)
  have h7 : ¬ p true 2 5 := fun t => c20569 h _x30 t _x41 _x36 h2 _x42 _x38 _x29 _x37
  have h8 : ¬ p true 2 4 := fun t => c27 h _x26 h3 h6 t _x37 _x38
  exact c1188 h _x29 _x30 h0 _x32 h4 h8 h7 _x36
theorem c20830 (_x41 : p true 4 6) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : ¬ p true 2 4 := fun t => c735 h _x27 _x26 _x38 _x33 t _x41
  have h3 : ¬ p true 2 5 := fun t => c731 h _x27 _x26 t _x33 _x37 _x41
  exact c1188 h _x29 _x30 h0 _x32 h1 h2 h3 _x36
theorem c20831 (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : ¬ p true 4 6 := fun t => c20830 h t _x30 _x36 _x26 _x38 _x32 _x29 _x27 _x33 _x37
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c20829 h h4 t _x30 _x36 _x26 _x38 _x32 _x29 _x37)
  have h6 : ¬ p true 2 5 := fun t => c715 h _x27 h2 _x37 _x33 t h5
  have h7 : ¬ p true 2 4 := fun t => c707 h _x27 h2 t _x33 _x38 h5
  exact c1188 h _x29 _x30 h0 _x32 h3 h7 h6 _x36
theorem c20832 (_x30 : p true 1 4) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x6 : ¬ p false 0 6) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c20826 h t _x6 _x33 _x9 _x37
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c47 h _x26 h4 _x30 t _x33 _x38
  have h8 : ¬ p true 5 6 := fun t => c515 h h2 h4 _x30 _x37 _x38 t
  have h9 : ¬ p true 2 5 := fun t => c51 h _x26 h4 _x30 _x37 _x33 t
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  exact c824 h _x9 h1 h6 h11 h12 h10
theorem c20833 (_x26 : p true 0 5) (_x38 : p true 3 5) (_x6 : ¬ p false 0 6) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c20828 h t _x6 _x33 _x9 _x37
  have h1 : ¬ p true 1 3 := fun t => c20826 h t _x6 _x33 _x9 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c20832 h t _x26 _x38 _x6 _x33 _x9 _x37
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c20831 h h8 t _x26 _x38 h0 h1 h3 _x33 _x37)
  have h10 : ¬ p true 2 4 := fun t => c737 h h3 _x26 _x38 _x37 t h9
  have h11 : ¬ p true 2 5 := fun t => c719 h h3 h5 _x37 _x38 t h9
  have h12 : ¬ p true 5 6 := fun t => c717 h _x26 h5 _x37 _x33 h9 t
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  exact c824 h _x9 h2 h7 h15 h14 h13
theorem c20834 (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 1 3 := fun t => c20826 h t _x6 h1 _x9 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h6 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h7 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p true 0 5 := fun t => c20833 h t h11 _x6 h1 _x9 _x37
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c18917 h h13 h10 h8 h3 t
  have h15 : ¬ p false 3 4 := fun t => c20811 h t h13 h1 h3 h4 _x37
  have h16 : ¬ p false 2 6 := fun t => c342 h h13 h8 t h10 h3 h0
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c1718 h h6 _x12 h15 _x17 _x6 h16 t h14)
  exact c17241 h h17 h16 _x6 h3 h5
theorem c20835 (_x42 : p true 5 6) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 1 6 := fun t => c20828 h t _x6 _x33 _x9 _x37
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c18937 h _x17 h1 h3 h5 t
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c20826 h t _x6 _x33 _x9 _x37
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h14 : ¬ p true 2 5 := fun t => c715 h h10 h12 _x37 _x33 t _x42
  have h15 : ¬ p true 2 6 := fun t => c717 h h7 h12 _x37 _x33 t _x42
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : ¬ p false 4 6 := fun t => c19020 h t h1 _x9 _x17 h16
  have h19 : ¬ p false 4 5 := fun t => c820 h _x9 h9 h1 h17 h16 t
  have h20 : ¬ p false 3 4 := fun t => c838 h h5 _x9 t _x17 h16 h17
  have h21 : ¬ p false 2 4 := fun t => c830 h h5 _x9 t h16 _x17 h1
  exact c1017 h h11 h13 h6 _x6 h21 h20 h19 h18
theorem c20836 (_x15 : p false 2 6) (_x42 : ¬ p true 5 6) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c18937 h _x17 h3 h5 _x11 t
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p false 4 5 := fun t => c19022 h _x9 h3 _x15 t _x17
  have h12 : ¬ p false 2 4 := fun t => c832 h h0 _x9 t _x15 h3 _x17
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : ¬ p false 2 5 := fun t => c17568 h h1 _x11 h11 _x15 h8 h12 t _x17 h6
  have h15 : ¬ p true 2 6 := fun t => c741 h _x27 h7 h13 _x37 _x33 t
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h17 : ¬ p true 4 6 := fun t => c731 h _x27 h7 h16 _x33 _x37 t
  exact c20484 h h17 h16 h7 h15 _x42 h13 h10 _x17 _x9 _x29 _x37
theorem c20837 (_x6 : ¬ p false 0 6) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p true 1 3 := fun t => c20826 h t _x6 h0 _x9 _x37
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p true 1 6 := fun t => c20828 h t _x6 h0 _x9 _x37
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c20834 h t _x6 _x12 _x9 _x37)
  have h15 : ¬ p false 0 5 := fun t => c18937 h h14 h8 h6 h13 t
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c20833 h h16 t _x6 h0 _x9 _x37
  have h18 : ¬ p true 5 6 := fun t => c20835 h t h14 _x6 h0 _x9 _x37
  have h19 : ¬ p false 2 6 := fun t => c20836 h t h18 h14 h13 h10 h9 h0 _x9 _x37
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t h19 _x6 h11 h1)
  have h22 : ¬ p true 4 5 := fun t => c17382 h t h6 h19 _x6 h11 h1
  have h23 : ¬ p false 4 6 := fun t => c17241 h t h19 _x6 h11 h1
  have h24 : ¬ p true 1 4 := fun t => c171 h h9 h2 t _x37 h0 h20
  have h25 : ¬ p false 2 4 := fun t => c830 h h13 _x9 t h21 h14 h8
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c20 h h23 t)
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c13 h h25 t)
  have h28 : ¬ p true 1 2 := fun t => c153 h h4 h2 t h20 h26 _x37
  have h29 : ¬ p true 2 5 := fun t => c731 h h9 h16 t h0 _x37 h26
  exact c19515 h h22 h29 h12 h4 h28 h17 h10 h27 h20 h24 _x37
theorem c20838 (_x26 : p true 0 5) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c20837 h t _x12 _x9 _x37)
  have h6 : ¬ p false 3 5 := fun t => c19013 h h0 h5 h2 t h4
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h9)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h12 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c17144 h t h13 h9
  have h15 : ¬ p false 2 5 := fun t => c330 h h5 h4 t h0 h13 h2
  have h16 : ¬ p false 2 4 := fun t => c210 h h5 h4 t _x9 h13 h2
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : ¬ p true 4 5 := fun t => c20768 h h11 t h8 h10 h17 _x26 h18 h7 _x37
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c618 h h5 t h20 _x9 h13 h2
  have h22 : ¬ p false 5 6 := fun t => c18946 h _x9 h5 t h20 h4
  exact c20766 h h22 h14 h21 _x9 h16 h5 _x37
theorem c20839 (_x8 : p false 1 3) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c20838 h t _x12 _x9 _x37
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c20837 h t _x12 _x9 _x37)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c618 h h3 h2 t _x9 _x8 h12
  have h14 : ¬ p false 5 6 := fun t => c18917 h h2 h12 h10 _x8 t
  have h15 : ¬ p false 2 6 := fun t => c342 h h2 h10 t h12 _x8 h0
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  exact c681 h h6 h8 h4 h18 h17 h16
theorem c20840 (_x40 : p true 4 5) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c20837 h t _x12 _x9 _x37)
  have h6 : ¬ p false 3 5 := fun t => c19013 h h0 h5 h2 t h4
  have h7 : ¬ p false 1 3 := fun t => c20839 h t _x12 _x9 _x37
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h6 t h8)
  have h10 : ¬ p true 0 5 := fun t => c20838 h t _x12 _x9 _x37
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h14 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h14)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h17 : ¬ p true 2 6 := fun t => c725 h h9 h15 _x40 h12 h13 t
  have h18 : ¬ p true 4 6 := fun t => c507 h h9 h16 h8 h12 _x40 t
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  exact c462 h h11 h4 h19 h20 _x9 h0
theorem c20841 (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c20837 h t _x12 _x9 _x37)
  have h9 : ¬ p false 3 5 := fun t => c19013 h h0 h8 h7 t h5
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p false 1 3 := fun t => c20839 h t _x12 _x9 _x37
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c20840 h t _x12 _x9 _x37
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c18893 h h0 t h14 h8 h5
  have h16 : ¬ p false 5 6 := fun t => c18946 h _x9 h8 t h14 h5
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  exact c509 h h2 h3 h12 h10 h18 h17
theorem c20842 (_x29 : p true 1 3) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c20841 h t _x9 _x37)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 5 6 := fun t => c18895 h h4 t _x9 h5 h2
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c18954 h h0 t h5 h4 h2
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h10)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h13 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c11779 h _x40 t _x29)
  have h16 : ¬ p true 3 5 := fun t => c509 h h11 h12 _x29 t h7 h9
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h19 : ¬ p false 0 6 := fun t => c18918 h h0 t h17 h4 h2
  have h20 : ¬ p false 2 6 := fun t => c19022 h _x9 h4 t h5 h18
  have h21 : ¬ p true 2 3 := fun t => c20826 h _x29 h19 t _x9 _x37
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h23 : ¬ p true 2 4 := fun t => c159 h h15 h12 _x29 _x37 t h22
  have h24 : ¬ p true 1 2 := fun t => c259 h h15 h11 _x37 _x29 t h22
  exact c1561 h h13 h24 h21 h23 h14 h1 h16 _x40
theorem c20843 (_x17 : p false 3 5) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c20842 h t _x40 _x9 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c20841 h t _x9 _x37)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 5 6 := fun t => c18895 h h5 t _x9 h6 h3
  have h8 : ¬ p false 4 6 := fun t => c18954 h h0 t h6 h5 h3
  have h9 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h10 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h11 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c19013 h h0 t h5 _x17 h12
  have h14 : ¬ p false 2 6 := fun t => c19022 h _x9 h5 t h6 _x17
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t h14 h13 h2 h9)
  exact c17374 h _x9 h3 h7 h10 h12 h6 h15 h8 h14 h2 h9
theorem c20844 (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c20841 h t _x9 _x37)
  have h2 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p false 4 6 := fun t => c18954 h h0 t h10 h9 h1
  have h12 : ¬ p false 5 6 := fun t => c18895 h h9 t _x9 h10 h1
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h14 : ¬ p true 1 3 := fun t => c20842 h t _x40 _x9 _x37
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c17144 h t h15 h2
  have h17 : ¬ p false 0 5 := fun t => c82 h t h7 h1 h15 _x9 h10
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p false 3 5 := fun t => c20843 h t _x40 _x9 _x37
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c543 h h18 h3 t h13 _x37 h20
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 2 5 := fun t => c842 h h22 _x9 h10 t h1 h9
  have h24 : ¬ p false 2 4 := fun t => c858 h h22 h0 h10 t h1 h9
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h26 : ¬ p false 0 6 := fun t => c2147 h h22 h23 h24 h12 h17 h0 h11 h16 t h7 h1 _x9
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h28 : ¬ p true 0 6 := fun t => c691 h t h5 h20 h25 h27 h13
  exact c6 h h26 h28
theorem c20845 (_x19 : p false 4 5) (_x6 : ¬ p false 0 6) (_x38 : p true 3 5) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c20844 h t _x9 _x37)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c20841 h t _x9 _x37)
  have h4 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c18954 h h0 t _x19 h11 h3
  have h13 : ¬ p false 5 6 := fun t => c18895 h h11 t _x9 _x19 h3
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : ¬ p true 1 3 := fun t => c507 h h1 h5 t _x38 h2 h14
  have h16 : ¬ p true 1 6 := fun t => c545 h h7 h5 t h14 h2 _x38
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : ¬ p false 0 4 := fun t => c17144 h t h17 h4
  have h20 : ¬ p false 0 5 := fun t => c82 h t h9 h3 h17 _x9 _x19
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c17382 h h2 h9 t _x6 h17 h4)
  have h22 : ¬ p false 2 5 := fun t => c842 h h18 _x9 _x19 t h3 h11
  have h23 : ¬ p false 2 4 := fun t => c858 h h18 h0 _x19 t h3 h11
  have h24 : ¬ p false 3 5 := fun t => c844 h h18 _x9 _x19 t h3 h21
  have h25 : ¬ p false 3 4 := fun t => c18953 h h0 h11 t h21 _x19
  exact c1768 h h19 h23 h25 h12 h20 h22 h24 h13
theorem c20846 (_x34 : p true 2 4) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p true 1 4 := fun t => c515 h _x27 h2 t _x37 _x38 _x42
  have h4 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h7 : ¬ p true 2 6 := fun t => c737 h _x27 _x26 _x38 _x37 _x34 t
  have h8 : ¬ p true 2 5 := fun t => c683 h _x27 h5 _x37 _x34 t _x42
  exact c1189 h _x29 h3 h0 _x32 h6 _x33 h8 h7
theorem c20847 (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : ¬ p true 1 4 := fun t => c515 h _x27 h3 t _x37 _x38 _x42
  have h6 : ¬ p true 2 4 := fun t => c20846 h t _x42 _x32 _x33 _x26 _x29 _x27 _x38 _x37
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c1190 h _x29 h5 h0 _x32 h4 _x33 h6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c19745 h _x33 t _x38 _x42 h2 h4 _x29 h6 h5 _x37)
  exact c719 h _x27 h2 _x37 _x38 h8 h7
theorem c20848 (_x20 : ¬ p false 4 6) (_x29 : ¬ p true 1 3) (_x6 : ¬ p false 0 6) (_x38 : p true 3 5) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c20844 h t _x9 _x37)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c17382 h h7 h5 t _x6 h1 h6)
  have h9 : ¬ p false 0 5 := fun t => c342 h t h5 h8 h3 h1 h0
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c20833 h h10 _x38 _x6 t _x9 _x37
  have h12 : ¬ p false 4 5 := fun t => c20845 h t _x6 _x38 _x9 _x37
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c20841 h t _x9 _x37)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h16 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h19 : ¬ p true 1 6 := fun t => c545 h h17 h15 t h18 h7 _x38
  have h20 : ¬ p true 5 6 := fun t => c20847 h t h19 h11 h10 _x29 h13 _x38 _x37
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c828 h h0 _x9 t h14 h3 h21
  have h23 : ¬ p false 3 4 := fun t => c836 h h0 _x9 t h14 h8 h21
  exact c16465 h h9 h14 h12 h23 h21 h22 h16 _x20 h0 h1 h6
theorem c20849 (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x38 : p true 3 5) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c20845 h t _x6 _x38 _x9 _x37
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c20841 h t _x9 _x37)
  have h4 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h7 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p true 1 3 := fun t => c6727 h _x17 _x6 t
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c17144 h t h12 h4
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20848 h t h11 _x6 _x38 _x9 _x37)
  have h15 : ¬ p false 2 5 := fun t => c848 h h0 _x9 h14 h10 h3 t
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c1067 h h4 h7 h13 _x6 h15 _x17 h1 t)
  have h18 : ¬ p true 2 6 := fun t => c719 h h2 h5 _x37 _x38 h16 t
  have h19 : ¬ p false 2 4 := fun t => c792 h h0 h12 h3 t h14 h17
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 5 6 := fun t => c683 h h2 h8 _x37 h20 h16 t
  have h22 : ¬ p true 4 6 := fun t => c691 h h2 h8 _x38 h16 h20 t
  have h23 : ¬ p true 1 4 := fun t => c49 h h8 h6 t h20 h16 _x38
  exact c20569 h h23 h16 h22 h18 h5 h21 _x38 h11 _x37
theorem c20850 (_x20 : ¬ p false 4 6) (_x6 : ¬ p false 0 6) (_x38 : p true 3 5) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c20844 h t _x9 _x37)
  have h2 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c20848 h _x20 t _x6 _x38 _x9 _x37)
  exact c507 h h0 h3 h5 _x38 h1 h4
theorem c20851 (_x6 : ¬ p false 0 6) (_x38 : p true 3 5) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c20841 h t _x9 _x37)
  have h2 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c20845 h t _x6 _x38 _x9 _x37
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c20849 h t _x6 _x38 _x9 _x37)
  have h9 : ¬ p false 0 4 := fun t => c88 h t h4 h1 h8 h0 _x9
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20850 h t _x6 _x38 _x9 _x37)
  have h11 : ¬ p false 2 5 := fun t => c19020 h h10 h6 _x9 h8 t
  have h12 : ¬ p false 2 6 := fun t => c846 h h0 _x9 h10 t h1 h8
  exact c17153 h h7 h0 h11 h4 h10 h12 _x6 h9 h2
theorem c20852 (_x6 : p false 0 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c20841 h t _x9 _x37)
  have h2 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c18918 h h0 _x6 t h5 h1
  have h7 : ¬ p false 0 4 := fun t => c18966 h h5 _x9 _x6 t h1
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c322 h _x6 h3 h1 h10 h0 t
  have h12 : ¬ p false 2 4 := fun t => c210 h _x6 h3 t _x9 h10 h5
  exact c20766 h h11 h7 h6 _x9 h12 _x6 _x37
theorem c20853 (_x42 : p true 5 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c20852 h t _x9 _x37
  have h2 : ¬ p true 3 5 := fun t => c20851 h h1 t _x9 _x37
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c20844 h t _x9 _x37)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c20841 h t _x9 _x37)
  have h7 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p true 1 6 := fun t => c549 h h10 h8 t _x42 h5 _x37
  have h16 : ¬ p true 1 3 := fun t => c503 h h4 h8 t _x37 h5 _x42
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c17382 h h5 h12 t h1 h18 h7)
  have h20 : ¬ p false 2 4 := fun t => c832 h h0 _x9 t h19 h14 h3
  have h21 : ¬ p false 4 6 := fun t => c846 h h0 _x9 t h19 h6 h3
  have h22 : ¬ p false 2 5 := fun t => c20616 h h3 h6 h17 h21 h19 t h7 h18 h14
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  exact c683 h h4 h10 _x37 h23 h24 _x42
theorem c20854 (_x8 : p false 1 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c20841 h t _x9 _x37)
  have h2 : ¬ p false 0 6 := fun t => c20852 h t _x9 _x37
  have h3 : ¬ p true 3 5 := fun t => c20851 h h2 t _x9 _x37
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c20853 h t _x9 _x37
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c19021 h t h6 h1 h4 _x9
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c18895 h h9 h6 _x9 t h1
  have h11 : ¬ p false 2 4 := fun t => c828 h h0 _x9 t h1 h9 h6
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c20844 h t _x9 _x37)
  have h13 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h14 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h15 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c17382 h h12 h16 t h2 _x8 h13)
  have h18 : ¬ p false 0 5 := fun t => c18917 h t h9 h16 _x8 h6
  have h19 : ¬ p false 3 4 := fun t => c836 h h0 _x9 t h1 h17 h6
  exact c16465 h h18 h1 h10 h19 h6 h11 h14 h7 h0 _x8 h13
theorem c20855 (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c20841 h t _x9 _x37)
  have h10 : ¬ p false 0 6 := fun t => c20852 h t _x9 _x37
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c20851 h h10 t _x9 _x37
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p true 5 6 := fun t => c20853 h t _x9 _x37
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c828 h h0 _x9 t h9 h8 h15
  have h17 : ¬ p false 4 6 := fun t => c19021 h t h15 h9 h13 _x9
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : ¬ p false 1 3 := fun t => c20854 h t _x9 _x37
  have h21 : p true 1 3 := Classical.byContradiction (fun t => c8 h h20 t)
  have h22 : ¬ p true 0 5 := fun t => c10284 h t h21
  have h23 : ¬ p true 2 3 := fun t => c20826 h h21 h10 t _x9 _x37
  have h24 : ¬ p true 1 2 := fun t => c227 h h11 h5 h21 t h18 h19
  have h25 : ¬ p true 2 6 := fun t => c159 h h11 h3 h21 _x37 h18 t
  exact c1555 h h6 h24 h23 h25 h22 h1 h12 h14
theorem c20856 (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x27 : p true 0 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c1554 h h5 _x28 _x33 _x36 _x26 h0 t _x42)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c1555 h h5 _x28 _x33 _x36 _x26 h0 t _x42)
  exact c575 h _x27 h4 h7 h6 h2 _x32
theorem c20857 (_x34 : p true 2 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x27 : p true 0 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h7 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h10 : ¬ p true 2 6 := fun t => c18613 h h7 h3 t _x29 _x34
  have h11 : ¬ p true 2 3 := fun t => c239 h _x27 h8 t _x34 h3 _x32
  have h12 : ¬ p true 1 2 := fun t => c245 h _x27 h8 _x37 _x34 t _x32
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c20856 h t h12 h11 h10 _x32 h1 _x27 _x37)
  have h14 : ¬ p true 4 5 := fun t => c549 h h8 h6 _x32 h13 t _x37
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c1556 h h9 h12 h11 h10 h1 h0 t h14)
  exact c547 h h5 h6 _x32 h13 h15 _x37
theorem c20858 (_x36 : ¬ p true 2 6) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h4 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h7 : ¬ p true 1 2 := fun t => c10828 h _x32 _x42 h2 h5 h0 _x37 _x36 t h3 _x41 _x34 _x26
  exact c1550 h h6 h7 _x34 _x36 _x26 h0 _x38 _x42
theorem c20859 (_x29 : p true 1 3) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h8 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h17 : ¬ p false 1 6 := fun t => c328 h h16 h11 _x12 h13 t h0
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c20857 h t h18 _x29 h2 _x37
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c19014 h h0 t h13 h20 h15
  have h22 : ¬ p false 3 4 := fun t => c636 h h16 h11 h20 t h13 _x21
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h24 : ¬ p true 5 6 := fun t => c16773 h t h10 h9 h22 _x6 h4 _x29 h2
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c13066 h _x6 _x29 h10 h4 h22 h1 t)
  have h26 : ¬ p true 3 5 := fun t => c575 h h2 h9 t h25 h4 h18
  have h27 : p true 2 6 := Classical.byContradiction (fun t => c20858 h t h26 h24 h23 h19 h18 h14 _x37)
  have h28 : ¬ p true 2 3 := fun t => c157 h h6 h7 _x29 t h27 h23
  have h29 : ¬ p true 1 2 := fun t => c259 h h2 h6 _x37 _x29 t h27
  exact c1560 h h10 h29 h28 h19 h14 h1 h26 h24
theorem c20860 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c20859 h t _x21 _x12 _x6 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c18917 h t h4 h2 h6 _x21
  have h8 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h9 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h10 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h11 : ¬ p false 4 5 := fun t => c18988 h h4 _x21 t _x13 h6
  have h12 : ¬ p false 3 4 := fun t => c18891 h h0 h4 _x21 _x13 t
  have h13 : ¬ p false 4 6 := fun t => c792 h h0 h6 _x12 _x13 t _x21
  exact c1018 h h9 h10 h7 _x6 h8 h12 h11 h13
theorem c20861 (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 2 4 := fun t => c20860 h t _x21 _x12 _x6 _x37
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c20859 h t _x21 _x12 _x6 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c18917 h t h5 h3 h7 _x21
  have h9 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h10 : ¬ p false 0 4 := fun t => c17144 h t h7 h9
  have h11 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h13 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c1020 h h9 h13 h8 _x6 h11 h0 t _x20)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c1019 h h9 h13 h8 _x6 h11 h0 t _x20)
  have h17 : ¬ p false 1 6 := fun t => c18986 h _x12 _x21 t h15 h16
  have h18 : ¬ p false 2 6 := fun t => c19070 h _x21 h15 h11 h17 h16 t h8 _x6 h10 h5
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  exact c181 h h14 h12 h19 h20 h1 _x37
theorem c20862 (_x21 : p false 5 6) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h2 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h3 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 1 3 := fun t => c20859 h t _x21 _x12 _x6 _x37
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c18917 h t h7 h5 h9 _x21
  have h11 : ¬ p false 2 4 := fun t => c20860 h t _x21 _x12 _x6 _x37
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20861 h t _x21 _x12 _x6 _x37)
  have h13 : ¬ p false 4 5 := fun t => c18954 h h0 h12 t h7 _x12
  have h14 : ¬ p false 3 4 := fun t => c18890 h h0 h12 _x12 _x21 t
  exact c1021 h h2 h3 h10 _x6 h1 h11 h14 h13
theorem c20863 (_x20 : p false 4 6) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p false 5 6 := fun t => c20862 h t _x12 _x6 _x37
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c515 h h1 h3 h5 _x37 t h7
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c19014 h h0 _x20 h15 t h9
  have h17 : ¬ p false 4 5 := fun t => c18954 h h0 _x20 t h15 _x12
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h20 : ¬ p true 2 5 := fun t => c395 h h1 h3 h5 h18 t h7
  have h21 : ¬ p true 1 6 := fun t => c549 h h11 h3 t h7 h19 _x37
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : ¬ p false 3 4 := fun t => c850 h h23 h0 h22 _x12 t _x20
  have h25 : ¬ p false 0 5 := fun t => c328 h t h13 _x12 h15 h23 h0
  exact c1021 h h2 h10 h25 _x6 h4 h16 h24 h17
theorem c20864 (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h2 : ¬ p false 5 6 := fun t => c20862 h t _x12 _x6 _x37
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h10 : ¬ p true 1 3 := fun t => c16773 h h3 h9 h5 _x16 _x6 h8 t h6
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c17144 h t h11 h1
  have h13 : ¬ p false 4 6 := fun t => c20863 h t _x12 _x6 _x37
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h15 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c1020 h h1 h4 t _x6 h7 _x13 _x16 h13)
  have h18 : ¬ p false 1 6 := fun t => c328 h h17 h14 _x12 h16 t h0
  have h19 : ¬ p false 2 6 := fun t => c342 h h17 h14 t h16 h11 h0
  exact c1835 h h12 h7 _x13 _x16 _x6 h18 h19 h2
theorem c20865 (_x5 : p false 0 5) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 4 6 := fun t => c20863 h t _x12 _x6 _x37
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p false 5 6 := fun t => c20862 h t _x12 _x6 _x37
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c515 h h4 h6 h8 _x37 t h10
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h13 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c328 h _x5 h16 _x12 h18 t h0
  have h20 : ¬ p false 2 6 := fun t => c342 h _x5 h16 t h18 _x8 h0
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h23 : ¬ p true 4 5 := fun t => c17382 h t h16 h20 _x6 _x8 h5
  have h24 : ¬ p true 0 5 := fun t => c565 h t h14 _x37 h8 h21 h10
  have h25 : ¬ p true 2 3 := fun t => c179 h h12 h6 h21 h22 t _x37
  have h26 : ¬ p true 2 4 := fun t => c181 h h14 h6 h21 h22 t _x37
  have h27 : ¬ p true 1 2 := fun t => c153 h h14 h6 t h22 h3 _x37
  exact c1561 h h15 h27 h25 h26 h24 h1 h11 h23
theorem c20866 (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c20863 h t _x12 _x6 _x37
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p false 5 6 := fun t => c20862 h t _x12 _x6 _x37
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c515 h h2 h4 h6 _x37 t h8
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h14 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p true 1 3 := fun t => c16773 h h8 h13 h12 _x16 _x6 h6 t h2
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c17144 h t h17 h3
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c20864 h t _x16 _x12 _x6 _x37)
  have h20 : ¬ p false 0 5 := fun t => c20865 h t h17 _x12 _x6 _x37
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c1018 h h3 h11 h20 _x6 h5 _x16 t h1)
  have h22 : ¬ p false 2 6 := fun t => c818 h h0 h17 h15 t h19 h21
  exact c17253 h h20 h19 h7 h11 h10 h21 h1 h22 h18 h3
theorem c20867 (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 h0)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t _x15 _x6 _x8 h0)
  exact c18957 h h2 _x16 _x11 h4 h3
theorem c20868 (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20866 h t _x12 _x6 _x37)
  have h2 : ¬ p false 4 6 := fun t => c20863 h t _x12 _x6 _x37
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c20862 h t _x12 _x6 _x37
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c515 h h3 h5 h7 _x37 t h9
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h15 : ¬ p true 1 3 := fun t => c10284 h h14 t
  have h16 : ¬ p true 1 6 := fun t => c565 h h14 h13 _x37 h7 t h9
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c20867 h t h18 h17 h1 _x6 _x37)
  have h20 : ¬ p false 4 5 := fun t => c860 h h18 h0 t h1 _x12 h19
  have h21 : ¬ p false 2 4 := fun t => c856 h h18 h0 h11 h1 t h19
  exact c1019 h h4 h12 _x5 _x6 h6 h21 h20 h2
theorem c20869 (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c20862 h t _x12 _x6 _x37
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p false 4 6 := fun t => c20863 h t _x12 _x6 _x37
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c20866 h t _x12 _x6 _x37)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c20868 h t _x12 _x6 _x37)
  have h18 : ¬ p false 1 6 := fun t => c328 h h17 h9 _x12 h11 t h0
  have h19 : ¬ p false 1 3 := fun t => c20865 h h17 t _x12 _x6 _x37
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p true 1 3 := Classical.byContradiction (fun t => c8 h h19 t)
  have h22 : ¬ p true 4 5 := fun t => c549 h h7 h5 h20 h13 t _x37
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h24 : ¬ p true 2 6 := fun t => c13347 h h1 h22 h21 h15 h3 _x37 t h7 h5
  have h25 : ¬ p false 2 6 := fun t => c658 h h17 h9 t h11 h16 h23
  exact c15 h h25 h24
theorem c20870 (_x16 : p false 3 4) (_x29 : p true 1 3) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 2 3 := fun t => c20869 h t _x6 _x37
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c18937 h h10 h7 h9 t h12
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 2 4 := fun t => c257 h h1 h5 t h3 _x29 h14
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h20 : ¬ p true 2 6 := fun t => c171 h h1 h19 h18 _x37 h3 t
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c18891 h h0 h7 t h16 _x16
  have h23 : ¬ p false 4 5 := fun t => c658 h h12 h9 h21 h7 _x16 t
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  exact c503 h h1 h19 _x29 _x37 h25 h24
theorem c20871 (_x29 : p true 1 3) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p false 2 3 := fun t => c20869 h t _x6 _x37
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c171 h h3 h5 h2 _x37 h7 t
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h10 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : ¬ p false 1 6 := fun t => c18937 h h17 h15 h13 t h18
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : ¬ p true 2 4 := fun t => c257 h h3 h9 t h7 _x29 h20
  have h22 : ¬ p true 1 2 := fun t => c261 h h3 h9 _x37 h7 t h20
  have h23 : ¬ p false 3 4 := fun t => c20870 h t _x29 _x6 _x37
  have h24 : ¬ p true 5 6 := fun t => c16773 h t h12 h11 h23 _x6 h2 _x29 h3
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c13066 h _x6 _x29 h12 h2 h23 h0 t)
  have h26 : p true 3 5 := Classical.byContradiction (fun t => c1550 h h12 h22 h21 h8 h16 h0 t h24)
  exact c575 h h3 h11 h26 h25 h2 h20
theorem c20872 (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p false 2 3 := fun t => c20869 h t _x6 _x37
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p true 2 6 := fun t => c171 h h7 h2 h6 _x37 h4 t
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p true 1 3 := fun t => c20871 h t _x6 _x37
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c342 h t h13 h9 h11 h15 h0
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c51 h h17 h2 h6 _x37 h4 t
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h21 : ¬ p false 4 5 := fun t => c818 h h0 h15 h11 h9 _x13 t
  exact c15193 h h11 h5 _x16 _x13 h0 h19 h21 h1 h13 h9 h20 h15
theorem c20873 (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p false 2 3 := fun t => c20869 h t _x6 _x37
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p true 2 6 := fun t => c171 h h7 h2 h6 _x37 h4 t
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p true 1 3 := fun t => c20871 h t _x6 _x37
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c342 h t h13 h9 h11 h15 h0
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c51 h h17 h2 h6 _x37 h4 t
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h21 : ¬ p false 2 4 := fun t => c20872 h t _x16 _x6 _x37
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c1020 h h1 h20 h16 _x6 h5 h21 _x16 t)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c1021 h h1 h20 h16 _x6 h5 h21 _x16 t)
  exact c18956 h h22 h11 h15 h23 h19
theorem c20874 (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p false 2 3 := fun t => c20869 h t _x6 _x37
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c171 h h11 h4 h2 _x37 h13 t
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p true 1 3 := fun t => c20871 h t _x6 _x37
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c342 h t h8 h15 h10 h17 h0
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c51 h h19 h4 h2 _x37 h13 t
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c20873 h t _x6 _x37)
  have h23 : ¬ p false 4 6 := fun t => c808 h h0 h17 h22 t h15 h21
  have h24 : ¬ p false 4 5 := fun t => c18953 h h0 h10 h22 h15 t
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c1019 h h3 h5 h18 _x6 h1 t h24 h23)
  have h27 : ¬ p false 5 6 := fun t => c18891 h h0 h10 t h26 h22
  have h28 : ¬ p false 1 6 := fun t => c852 h t h0 h21 h26 h22 h10
  have h29 : p true 5 6 := Classical.byContradiction (fun t => c21 h h27 t)
  have h30 : p true 1 6 := Classical.byContradiction (fun t => c11 h h28 t)
  exact c549 h h6 h4 h30 h29 h25 _x37
theorem c20875 (_x16 : p false 3 4) (_x8 : p false 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c20874 h t _x37)
  have h6 : ¬ p false 3 5 := fun t => c19013 h h0 h5 h2 t h4
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : ¬ p false 2 5 := fun t => c330 h h5 h4 t h0 _x8 h2
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c49 h h9 h13 h11 t h15 h7
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c18962 h t h5 _x8 _x16 h4
  have h19 : ¬ p false 1 6 := fun t => c214 h h5 h4 h17 _x16 _x8 t
  have h20 : ¬ p false 0 5 := fun t => c94 h t h4 h17 _x16 _x8 h0
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  exact c543 h h23 h13 h22 h21 _x37 h7
theorem c20876 (_x33 : ¬ p true 2 3) (_x8 : p false 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c20874 h t _x37)
  have h6 : ¬ p false 3 5 := fun t => c19013 h h0 h5 h2 t h4
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : ¬ p false 2 5 := fun t => c330 h h5 h4 t h0 _x8 h2
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c49 h h9 h13 h11 t h15 h7
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h12)
  have h18 : ¬ p true 1 2 := fun t => c31 h h17 h13 t h15 h7 _x37
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h20 : ¬ p false 5 6 := fun t => c322 h h5 h4 h19 _x8 h0 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 0 6 := fun t => c515 h t h13 h11 _x37 h7 h21
  have h23 : ¬ p true 1 6 := fun t => c577 h h17 h9 h7 h21 t h11
  have h24 : ¬ p true 4 6 := fun t => c525 h h9 h13 h11 t h21 h7
  exact c1611 h h3 h18 _x33 h16 h22 h23 h1 h24
theorem c20877 (_x8 : p false 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c20874 h t _x37)
  have h6 : ¬ p false 3 5 := fun t => c19013 h h0 h5 h2 t h4
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p false 2 5 := fun t => c330 h h5 h4 t h0 _x8 h2
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c49 h h13 h11 h9 t h15 h7
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c20875 h t _x8 _x37
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c20876 h t _x8 _x37)
  have h20 : ¬ p true 0 5 := fun t => c51 h t h11 h9 _x37 h19 h15
  have h21 : ¬ p true 4 5 := fun t => c55 h h13 h11 h9 t h15 h19
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : ¬ p false 2 3 := fun t => c18918 h h0 h5 h22 h2 t
  have h25 : ¬ p false 5 6 := fun t => c18917 h h22 h2 h4 _x8 t
  have h26 : ¬ p false 2 6 := fun t => c342 h h22 h4 t h2 _x8 h0
  have h27 : ¬ p false 1 6 := fun t => c18930 h h5 h17 t h23 h22
  have h28 : ¬ p false 4 6 := fun t => c18928 h h0 t h5 h17 h22
  exact c1717 h h12 h24 h18 h6 h27 h26 h28 h25
theorem c20878 (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20718 h t _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c20764 h t _x37
  have h7 : ¬ p false 0 1 := fun t => c20825 h t _x37
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h7)
  have h10 : ¬ p false 1 4 := fun t => c20855 h t _x37
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c20874 h t _x37)
  have h13 : ¬ p false 3 5 := fun t => c19013 h h0 h12 h3 t h5
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p false 1 3 := fun t => c20877 h t _x37
  have h16 : p true 1 3 := Classical.byContradiction (fun t => c8 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c10284 h t h16
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h6 t h16)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13058 h h10 t h16 h13)
  have h20 : ¬ p true 1 2 := fun t => c7932 h t h16 h10 h13
  have h21 : ¬ p true 5 6 := fun t => c587 h h18 h9 h11 h16 h14 t
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h23 : ¬ p false 2 3 := fun t => c18918 h h0 h12 h22 h3 t
  have h24 : ¬ p false 4 6 := fun t => c18928 h h0 t h12 h19 h22
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c20 h h24 t)
  have h27 : ¬ p true 2 6 := fun t => c157 h h9 h8 h16 h25 t h26
  have h28 : ¬ p true 2 4 := fun t => c155 h h18 h8 h16 h25 t h26
  have h29 : ¬ p true 4 5 := fun t => c507 h h18 h8 h16 h14 t h26
  exact c1549 h h4 h20 h28 h27 h17 h1 h29 h21
theorem c20879 (_x16 : ¬ p false 3 4) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  exact c16 h _x16 h0
theorem c20881 (_x34 : ¬ p true 2 4) (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 0 3 := fun t => c18922 h h1 h0 h5 t h4
  have h7 : ¬ p false 1 4 := fun t => c442 h _x6 _x2 h5 t h1 _x21
  have h8 : ¬ p false 3 6 := fun t => c18891 h h1 t _x21 h5 h0
  have h9 : ¬ p false 4 6 := fun t => c18928 h h1 t _x6 h5 h4
  have h10 : ¬ p false 3 5 := fun t => c634 h _x6 _x2 h5 h0 t _x21
  have h11 : ¬ p false 0 4 := fun t => c18970 h h1 _x21 t h5 _x6
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c1629 h h6 _x8 _x12 h8 h11 h7 t h9)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c20200 h h13 _x33 _x21 _x24 _x38 t _x6 _x34 _x30 h12)
  exact c13062 h h12 h7 h2 h14 h10
theorem c20882 (_x13 : p false 2 4) (_x34 : p true 2 4) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 3 6 := fun t => c18891 h h0 t _x21 _x13 h1
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c11192 h _x13 t _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  exact c167 h h3 _x22 _x30 _x34 _x33 h4
theorem c20883 (_x39 : p true 3 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c167 h t _x22 _x30 _x34 _x33 _x39
  have h2 : ¬ p true 2 6 := fun t => c169 h _x24 _x22 _x30 _x34 t _x39
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  exact c19016 h h0 _x6 h3 h4 h5
theorem c20884 (_x34 : p true 2 4) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c20882 h t _x34 _x21 _x33 _x30 _x22 _x29
  have h5 : ¬ p true 3 6 := fun t => c20883 h t _x34 _x33 _x30 _x24 _x22 _x29 _x6
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c612 h _x6 h3 h1 t h0 h6
  have h8 : ¬ p false 3 5 := fun t => c19013 h h1 _x6 h6 t _x2
  exact c13058 h h7 h4 _x29 h8
theorem c20885 (_x21 : p false 5 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c20884 h t _x21 _x33 _x30 _x24 _x22 _x2 h2 _x6
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c20881 h h5 t _x21 _x33 _x30 _x24 _x38 _x2 _x8 _x6)
  have h8 : ¬ p false 0 3 := fun t => c18922 h h0 h1 h6 t h4
  have h9 : ¬ p false 1 4 := fun t => c442 h _x6 _x2 h6 t h0 _x21
  have h10 : ¬ p false 3 6 := fun t => c18891 h h0 t _x21 h6 h1
  have h11 : ¬ p false 4 6 := fun t => c18928 h h0 t _x6 h6 h4
  have h12 : ¬ p false 3 5 := fun t => c634 h _x6 _x2 h6 h1 t _x21
  have h13 : ¬ p false 0 4 := fun t => c18970 h h0 _x21 t h6 _x6
  have h14 : ¬ p false 4 5 := fun t => c622 h _x6 _x2 h7 h1 t _x21
  exact c1624 h h8 _x8 h12 h10 h13 h9 h14 h11
theorem c20886 (_x33 : p true 2 3) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c20885 h t _x33 _x30 _x24 _x38 _x22 _x2 _x8 _x6
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c525 h _x24 _x22 _x30 t h6 _x38
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c18928 h h0 h8 _x6 t h4
  have h10 : ¬ p false 4 5 := fun t => c18893 h h0 h8 t _x6 _x2
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : ¬ p true 2 5 := fun t => c49 h _x24 _x22 _x30 h11 t _x38
  have h14 : ¬ p true 1 6 := fun t => c827 h t _x30 h11 _x33 _x38 h6
  have h15 : ¬ p true 0 6 := fun t => c551 h t _x24 h2 _x30 h12 h6
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h15 h2)
  exact c19019 h h8 h1 h17 h18 h16
theorem c20887 (_x42 : p true 5 6) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c521 h _x24 _x22 _x30 t _x42 _x39
  have h1 : ¬ p true 0 6 := fun t => c587 h t _x25 _x30 _x29 _x38 _x42
  exact c11779 h h0 h1 _x29
theorem c20888 (_x30 : p true 1 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c20886 h t _x30 _x24 _x38 _x22 _x2 _x8 _x6
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c18918 h h0 _x6 h4 t h6
  have h8 : ¬ p false 0 4 := fun t => c18927 h h0 h1 h6 h4 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h11 : ¬ p true 5 6 := fun t => c20887 h t h10 h9 _x30 _x24 _x38 _x22 h2
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c18977 h h0 h12 _x6 t h6
  have h14 : ¬ p false 4 5 := fun t => c622 h _x6 _x2 h6 h1 t h12
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h13 t h2)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  exact c519 h h15 _x22 _x30 h16 _x38 h9
theorem c20889 (_x21 : p false 5 6) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c18932 h t h0 _x9 _x2 h3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h4 t _x29)
  have h6 : ¬ p false 2 3 := fun t => c86 h h3 _x2 t h0 _x9 h1
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c18916 h _x9 h3 t _x21 _x2
  have h9 : ¬ p false 2 4 := fun t => c442 h _x6 _x2 t _x9 h1 _x21
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  exact c155 h h5 _x22 _x29 h7 h11 h10
theorem c20890 (_x9 : p false 1 4) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c18947 h _x9 _x6 _x2 t h0
  have h5 : ¬ p false 2 3 := fun t => c86 h h3 _x2 t h0 _x9 h1
  have h6 : ¬ p false 3 5 := fun t => c18932 h t h0 _x9 _x2 h3
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h6 t _x29)
  have h10 : ¬ p false 5 6 := fun t => c20889 h t _x9 _x22 _x2 _x29 _x6
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c275 h h9 _x22 _x29 h8 t h11
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c100 h t _x2 h13 h1 _x9 h0
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c18222 h t h7 h6 _x29 h13)
  have h16 : ¬ p true 2 4 := fun t => c155 h h9 _x22 _x29 h8 t h15
  have h17 : ¬ p true 4 5 := fun t => c507 h h9 _x22 _x29 _x38 t h15
  have h18 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 _x38 h11 h15
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h18 t)
  exact c19655 h h6 h5 h10 h20 h14 h22 h21 h13 _x29 h19 _x9
theorem c20891 (_x38 : p true 3 5) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c20890 h t _x38 _x22 _x2 h2 _x6
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c20888 h h6 t _x38 _x22 _x2 _x8 _x6
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h8 _x2)
  have h10 : ¬ p false 2 4 := fun t => c18922 h h1 h0 t h8 h4
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c13058 h h5 h10 h2 t)
  have h13 : ¬ p false 3 6 := fun t => c19013 h h1 _x6 t h12 _x2
  have h14 : ¬ p false 2 6 := fun t => c19016 h h1 _x6 h12 h8 t
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  exact c163 h h9 _x22 h2 h15 h16 h11
theorem c20892 (_x34 : p true 2 4) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 2 6 := fun t => c163 h _x25 _x22 _x29 _x39 t _x34
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c19016 h h0 _x6 h1 t h4
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h5 t _x29)
  have h8 : ¬ p true 2 3 := fun t => c20883 h _x39 _x34 t _x30 h6 _x22 _x29 _x6
  have h9 : ¬ p true 1 2 := fun t => c255 h h7 _x25 _x34 t _x29 _x39
  have h10 : ¬ p true 0 2 := fun t => c211 h h7 t _x34 _x30 _x29 _x39
  exact c20034 h _x38 _x22 h8 h9 h6 h2 h10 _x34 _x30 _x39
theorem c20893 (_x22 : p true 0 1) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 3 5 := fun t => c20891 h t _x22 _x2 _x8 _x6
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c19013 h h0 _x6 t h6 _x2
  have h8 : ¬ p false 0 4 := fun t => c18994 h h0 h1 _x2 h6 t
  have h9 : ¬ p false 1 4 := fun t => c18932 h h6 h1 t _x2 h4
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h13 : ¬ p true 2 4 := fun t => c20892 h t h12 h11 h10 h5 _x22 h2 _x6
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c18922 h h0 h1 h14 t h4
  have h16 : ¬ p false 5 6 := fun t => c634 h _x6 _x2 h14 h1 h6 t
  have h17 : ¬ p false 2 6 := fun t => c736 h _x6 h4 h6 h1 h14 t
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  exact c13313 h h18 h11 h20 h12 h19 h13 h10 h2
theorem c20894 (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 1 := fun t => c20893 h t _x2 _x8 _x6
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c18958 h h0 _x6 h3 _x13 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c18931 h h0 h3 t _x13 h8
  have h10 : ¬ p false 4 6 := fun t => c18928 h h1 t _x6 _x13 h8
  have h11 : ¬ p false 0 3 := fun t => c18922 h h1 h0 _x13 t h8
  have h12 : ¬ p true 5 6 := fun t => c13310 h t h5 _x9 h9 h6
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c13067 h t _x13 h9 _x2 h13 h1 h6
  have h15 : ¬ p false 4 5 := fun t => c18949 h _x6 h13 h3 t _x13
  exact c1624 h h11 _x8 h9 h4 h14 _x9 h15 h10
theorem c20895 (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 1 := fun t => c20893 h t _x2 _x8 _x6
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t h4)
  have h9 : ¬ p false 0 3 := fun t => c18922 h h1 h0 h7 t h6
  have h10 : ¬ p false 4 6 := fun t => c18928 h h1 t _x6 h7 h6
  have h11 : ¬ p false 3 5 := fun t => c18931 h h0 h3 t h7 h6
  have h12 : ¬ p false 3 6 := fun t => c18958 h h0 _x6 h3 h7 t
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c20894 h t h7 _x2 _x8 _x6)
  have h18 : ¬ p false 2 3 := fun t => c86 h h6 _x2 t h0 h17 h1
  have h19 : ¬ p false 5 6 := fun t => c442 h _x6 _x2 h7 h17 h1 t
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : ¬ p true 1 2 := fun t => c235 h h8 h13 h20 t _x30 h14
  have h23 : ¬ p true 0 4 := fun t => c587 h h8 t _x30 h4 h15 h21
  exact c13189 h _x30 h7 h23 _x2 h22 h16 h21 h3 h4 h14 h11
theorem c20896 (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c18932 h t h0 _x9 _x2 h4
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h5 t h2)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h8 : ¬ p false 2 3 := fun t => c86 h h4 _x2 t h0 _x9 h1
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p false 3 6 := fun t => c18947 h _x9 _x6 _x2 t h0
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c20895 h t _x30 _x2 _x8 _x6)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : ¬ p true 2 6 := fun t => c18613 h _x3 _x30 t h2 h11
  have h14 : ¬ p true 1 6 := fun t => c239 h h6 h12 h9 h11 _x30 t
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 2 4 := fun t => c492 h _x6 h4 h1 _x9 t h15
  have h18 : ¬ p false 4 6 := fun t => c462 h h4 _x2 h15 t _x9 h1
  have h19 : ¬ p false 4 5 := fun t => c18912 h _x9 _x6 h15 t h4
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c1623 h _x3 _x8 h5 h10 t h17 h19 h18)
  have h22 : ¬ p true 2 5 := fun t => c691 h h6 h12 h7 t h11 h20
  have h23 : ¬ p false 2 5 := fun t => c472 h h4 h21 _x9 h16 h15 t
  exact c14 h h23 h22
theorem c20897 (_x9 : p false 1 4) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c18932 h t h1 _x9 _x2 h4
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h5 t h2)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c20896 h t _x9 _x30 _x2 _x8 _x6)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h8 _x2)
  have h10 : ¬ p false 5 6 := fun t => c562 h _x6 h8 h1 _x9 h0 t
  have h11 : ¬ p true 5 6 := fun t => c587 h h7 h9 _x30 h2 h6 t
  exact c21 h h10 h11
theorem c20898 (_x30 : p true 1 4) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : ¬ p true 0 1 := fun t => c20893 h t _x2 _x8 _x6
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c20895 h t _x30 _x2 _x8 _x6)
  have h9 : ¬ p false 1 4 := fun t => c20897 h t _x30 _x2 _x8 _x6
  have h10 : ¬ p false 2 4 := fun t => c20894 h h9 t _x2 _x8 _x6
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c13058 h h9 h10 h5 t)
  have h12 : ¬ p false 3 6 := fun t => c19013 h h1 _x6 t h11 _x2
  have h13 : ¬ p false 0 4 := fun t => c18994 h h1 h0 _x2 h11 t
  have h14 : ¬ p false 4 6 := fun t => c526 h _x6 h4 h1 h11 h0 t
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h17 : ¬ p false 2 6 := fun t => c19206 h h1 h14 h4 h11 h13 _x6 t h7 h10
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c18613 h t _x30 h18 h5 h8)
  have h20 : ¬ p true 0 2 := fun t => c223 h h16 t h18 h15 h5 _x30
  have h21 : ¬ p false 4 5 := fun t => c18952 h h1 h0 t _x2 h19
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c5002 h h12 h14 t h17 h19 _x2 h4)
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h24 : ¬ p false 1 6 := fun t => c19017 h _x6 h19 t h22 h11
  have h25 : ¬ p true 2 5 := fun t => c821 h _x30 h5 h15 h18 t h23
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h27 : p false 5 6 := Classical.byContradiction (fun t => c20005 h h10 h12 h24 t h7 h17 _x2 h11 h13 h21)
  have h28 : ¬ p true 3 5 := fun t => c815 h h26 h5 t h23 h8 h18
  have h29 : ¬ p true 0 3 := fun t => c233 h h16 t h5 h26 h18 h8
  have h30 : ¬ p false 2 3 := fun t => c18977 h h1 h27 _x6 h19 t
  have h31 : p true 2 3 := Classical.byContradiction (fun t => c12 h h30 t)
  have h32 : ¬ p true 5 6 := fun t => c801 h _x30 h5 h31 h18 t h23
  exact c3178 h h20 h3 h29 h32 h31 h28 h26 h2 h8 h25 h5
theorem c20899 (_x3 : p false 0 3) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h3 : ¬ p false 4 5 := fun t => c18952 h h1 h0 t _x2 _x3
  have h4 : ¬ p false 2 5 := fun t => c100 h _x3 _x2 t h1 _x9 h0
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  exact c723 h _x27 h2 h5 h6 _x33 _x39
theorem c20900 (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 4 := fun t => c20898 h t _x2 _x8 _x6
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c18947 h h3 _x6 _x2 t h0
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c86 h h8 _x2 t h0 h3 h1
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p false 3 5 := fun t => c18932 h t h0 h3 _x2 h8
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h11 t h6)
  have h13 : ¬ p false 0 3 := fun t => c20899 h t h12 h10 h5 h3 _x2
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h15 : ¬ p true 0 1 := fun t => c20893 h t _x2 _x8 _x6
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h18 : ¬ p true 2 5 := fun t => c723 h h12 _x25 h17 t h10 h5
  have h19 : ¬ p true 2 6 := fun t => c725 h h12 _x25 h17 h14 h10 t
  have h20 : ¬ p true 1 6 := fun t => c605 h h12 _x25 h17 h14 h6 t
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h24 : ¬ p false 4 6 := fun t => c18902 h t _x6 h21 h3 h8
  have h25 : ¬ p false 0 4 := fun t => c472 h h8 t h3 h23 h22 h21
  have h26 : ¬ p false 2 4 := fun t => c492 h _x6 h8 h1 h3 t h22
  exact c19844 h _x8 h23 h21 h13 h26 _x19 h25 h24 h6 h16 _x2 h22
theorem c20901 (_x25 : p true 0 4) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 1 4 := fun t => c20898 h t _x2 _x8 _x6
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c18947 h h3 _x6 _x2 t h0
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c86 h h8 _x2 t h0 h3 h1
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p false 3 5 := fun t => c18932 h t h0 h3 _x2 h8
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h11 t h6)
  have h13 : ¬ p false 0 3 := fun t => c20899 h t h12 h10 h5 h3 _x2
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h15 : ¬ p true 0 1 := fun t => c20893 h t _x2 _x8 _x6
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c20900 h t _x25 _x2 _x8 _x6)
  have h18 : ¬ p false 4 6 := fun t => c18893 h h1 t h17 _x6 _x2
  have h19 : ¬ p false 5 6 := fun t => c18946 h h3 _x6 t h17 _x2
  have h20 : ¬ p false 2 6 := fun t => c18912 h h3 _x6 t h17 h8
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1727 h h13 _x8 h9 h11 t h20 h18 h19)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c12544 h h14 t h20 _x25 _x2 h16 h18)
  exact c454 h _x6 _x2 h22 h17 h3 h21
theorem c20902 (_x19 : p false 4 5) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 4 := fun t => c20901 h t _x2 _x8 _x6
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p true 1 4 := fun t => c20898 h t _x2 _x8 _x6
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c18947 h h5 _x6 _x2 t h0
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c86 h h10 _x2 t h0 h5 h1
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c18932 h t h0 h5 _x2 h10
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h13 t h8)
  have h15 : ¬ p false 0 3 := fun t => c20899 h t h14 h12 h7 h5 _x2
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h18 : ¬ p true 0 1 := fun t => c20893 h t _x2 _x8 _x6
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c18893 h h1 t _x19 _x6 _x2
  have h21 : ¬ p false 5 6 := fun t => c18946 h h5 _x6 t _x19 _x2
  have h22 : ¬ p false 2 6 := fun t => c18912 h h5 _x6 t _x19 h10
  have h23 : ¬ p false 2 4 := fun t => c19668 h h21 _x19 h3 h19 _x2 h8 t h5
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c1727 h h15 _x8 h11 h13 t h22 h20 h21)
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  have h27 : ¬ p false 2 5 := fun t => c18950 h _x6 h3 h25 t _x19
  have h28 : ¬ p true 2 5 := fun t => c691 h h14 h16 h17 t h26 h24
  exact c14 h h27 h28
theorem c20903 (_x20 : p false 4 6) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 3 6 := fun t => c18947 h _x9 _x6 _x2 t h0
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 2 3 := fun t => c86 h _x5 _x2 t h0 _x9 h1
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c20899 h t _x27 h5 h3 _x9 _x2
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p false 3 5 := fun t => c18932 h t h0 _x9 _x2 _x5
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c18928 h h1 _x20 _x6 t _x5
  have h11 : ¬ p false 2 6 := fun t => c462 h _x5 _x2 t _x20 _x9 h1
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  exact c695 h _x27 h7 h9 _x40 h12 h13
theorem c20904 (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c20893 h t _x2 _x8 _x6
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p true 1 4 := fun t => c20898 h t _x2 _x8 _x6
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c18947 h h8 _x6 _x2 t h0
  have h10 : ¬ p false 2 3 := fun t => c86 h h4 _x2 t h0 h8 h1
  have h11 : ¬ p false 3 5 := fun t => c18932 h t h0 h8 _x2 h4
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h11 t h2)
  have h15 : ¬ p false 0 3 := fun t => c20899 h t h14 h13 h12 h8 _x2
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c20901 h t _x2 _x8 _x6
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c20902 h t _x2 _x8 _x6
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h21 : ¬ p false 4 6 := fun t => c20903 h t h20 h14 h8 _x2 h4 _x6
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h23 : ¬ p true 2 5 := fun t => c675 h h14 h16 h13 t h20 h22
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h25 : ¬ p false 2 6 := fun t => c470 h _x6 h18 h8 h1 h24 t
  have h26 : ¬ p false 5 6 := fun t => c18943 h h8 t h18 _x6 h24
  have h27 : p true 2 6 := Classical.byContradiction (fun t => c15 h h25 t)
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c1727 h h15 _x8 h10 h11 t h25 h21 h26)
  have h29 : ¬ p true 2 4 := fun t => c19549 h h26 _x8 h24 _x2 h15 h6 t h27 h8
  have h30 : ¬ p false 2 4 := fun t => c496 h _x6 h4 h24 t h8 h28
  exact c13 h h30 h29
theorem c20905 (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c11418 h _x17 t _x29)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h3 : ¬ p true 2 3 := fun t => c627 h h1 _x23 t h0 _x40 _x41
  exact c12 h h2 h3
theorem c20906 (_x33 : p true 2 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c20905 h t _x41 _x40 _x23 _x29)
  have h2 : ¬ p true 2 5 := fun t => c795 h _x32 _x29 _x33 t _x40 _x41
  have h3 : ¬ p true 0 4 := fun t => c205 h t _x23 _x33 _x29 _x32 _x41
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h3 t)
  exact c18995 h h5 h0 h1 h4 h6
theorem c20907 (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 4 := fun t => c18927 h h0 h1 _x12 _x5 t
  have h3 : ¬ p false 0 3 := fun t => c19031 h h1 _x9 _x5 t _x14
  have h4 : ¬ p false 0 1 := fun t => c50 h _x5 t _x9 h1 _x12 _x14
  exact c1136 h h4 _x2 h3 h2 _x11 _x15 _x18 _x20
theorem c20908 (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x40 : p true 4 5) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h10 : ¬ p true 2 3 := fun t => c20906 h t h9 h5 _x40 h4 _x29
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c18927 h h0 h1 h11 h8 t
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c193 h h13 h4 t _x29 h6 h5
  have h15 : ¬ p true 3 5 := fun t => c5792 h h11 _x29 t h4
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h17 : ¬ p true 1 4 := fun t => c223 h h13 h4 h16 h6 _x29 t
  have h18 : ¬ p false 2 5 := fun t => c20907 h t _x15 h11 _x11 _x20 _x18 _x9 _x2 h8
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c701 h h13 t h6 h16 h19 _x40
  have h21 : ¬ p true 0 1 := fun t => c421 h h13 t h9 h16 h19 _x40
  exact c1261 h h21 h14 h17 h3 h20 h10 h2 h15
theorem c20909 (_x20 : ¬ p false 4 6) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c612 h _x6 h4 h0 _x9 h1 t
  have h6 : ¬ p false 0 2 := fun t => c20904 h t _x8 _x6
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c20905 h t h8 _x40 h7 h2)
  have h10 : ¬ p false 1 6 := fun t => c616 h _x6 h4 h9 h1 _x9 t
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c20906 h t h11 h8 _x40 h7 h2
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c18927 h h0 h1 h13 h4 t
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c20908 h t h10 _x20 _x40 h5 _x9 h6 h2)
  have h16 : ¬ p false 0 3 := fun t => c19032 h _x9 h1 t _x6 h15
  have h17 : ¬ p false 5 6 := fun t => c836 h h0 _x9 h1 h13 h15 t
  have h18 : ¬ p false 0 1 := fun t => c170 h _x6 t _x9 h1 h13 h15
  exact c1133 h h18 h6 h16 h14 h10 h5 _x20 h17
theorem c20910 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c18928 h h1 _x20 _x6 t h3
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p false 0 1 := fun t => c526 h _x6 t h1 _x17 h0 _x20
  have h7 : ¬ p false 2 6 := fun t => c19018 h h1 _x20 t _x17 h0
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  exact c163 h h9 h8 _x29 _x39 h10 h5
theorem c20911 (_x40 : p true 4 5) (_x9 : p false 1 4) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c612 h _x6 h4 h1 _x9 h0 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p false 0 2 := fun t => c20904 h t _x8 _x6
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20909 h t _x40 _x9 _x8 _x6)
  have h10 : ¬ p false 2 4 := fun t => c18928 h h1 h9 _x6 t h4
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p false 3 5 := fun t => c20910 h t h9 h6 h2 _x6
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h12 t h2)
  exact c639 h h14 h8 h11 _x40 h13 h6
theorem c20912 (_x20 : p false 4 6) (_x9 : p false 1 4) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c20911 h t _x9 _x8 _x6
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c18912 h _x9 _x6 t h6 h4
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c11779 h h5 t h2)
  have h9 : ¬ p false 3 6 := fun t => c612 h _x6 h4 h1 _x9 h0 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c20904 h t _x8 _x6
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c18928 h h1 _x20 _x6 t h4
  have h14 : ¬ p false 2 5 := fun t => c18902 h _x20 _x6 t _x9 h4
  have h15 : ¬ p false 3 5 := fun t => c20910 h t _x20 h10 h2 _x6
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c19190 h h1 _x20 h15 _x6 t h11 h4 h7 h0 _x9 h9 h13)
  have h19 : ¬ p true 1 6 := fun t => c335 h h8 h12 h16 h17 h2 t
  have h20 : ¬ p false 1 6 := fun t => c566 h _x6 h18 h0 h6 h1 t
  exact c11 h h20 h19
theorem c20913 (_x32 : p true 1 6) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p true 0 3 := fun t => c217 h t _x23 _x34 _x41 _x32 _x29
  have h2 : ¬ p true 2 5 := fun t => c811 h _x32 _x29 _x38 t _x34 _x41
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  exact c18898 h _x1 h0 h3 h4 _x19
theorem c20914 (_x34 : p true 2 4) (_x38 : p true 3 5) (_x9 : p false 1 4) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 4 6 := fun t => c20912 h t _x9 _x8 _x6
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p false 0 2 := fun t => c20904 h t _x8 _x6
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h7 : ¬ p true 4 5 := fun t => c20911 h t _x9 _x8 _x6
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c11779 h h7 t h6)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t h6 _x38 h5
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c203 h h8 h5 h10 h6 t h3
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h15 : ¬ p false 2 6 := fun t => c18912 h _x9 _x6 t h14 h13
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p false 3 6 := fun t => c612 h _x6 h13 h1 _x9 h0 t
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c165 h h5 t h6 h18 h3 _x34
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h21 : ¬ p true 1 6 := fun t => c20913 h t h20 _x34 _x38 h3 h14 h5 h6
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 0 3 := fun t => c566 h _x6 t h0 h14 h1 h22
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h25 : ¬ p true 5 6 := fun t => c645 h h24 h5 _x34 h3 t _x38
  have h26 : ¬ p true 2 5 := fun t => c691 h h8 h24 _x38 t _x34 h3
  have h27 : ¬ p true 1 2 := fun t => c227 h h8 h24 h6 t _x34 h3
  exact c19527 h h25 h27 h12 h8 h21 h26 h24 h19 _x34 h16 h11
theorem c20915 (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 4 6 := fun t => c20912 h t _x9 _x8 _x6
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c20911 h t _x9 _x8 _x6
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c18912 h _x9 _x6 t h7 h5
  have h9 : ¬ p false 3 6 := fun t => c612 h _x6 h5 h1 _x9 h0 t
  have h10 : ¬ p false 0 2 := fun t => c20904 h t _x8 _x6
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p false 2 3 := fun t => c5792 h t h3 h12 h11
  have h14 : ¬ p true 2 4 := fun t => c20914 h t h12 _x9 _x8 _x6
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c18922 h h1 h0 h15 t h5
  have h17 : ¬ p false 1 6 := fun t => c18930 h _x6 h15 t h7 h5
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c1727 h h16 _x8 h13 _x17 h17 h8 h2 t)
  have h19 : ¬ p false 0 4 := fun t => c18970 h h1 h18 t h15 _x6
  exact c19758 h _x6 h9 h16 h7 h2 h8 h18 h19 h10 h5 h15
theorem c20917 (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c18922 h h0 h1 _x13 t h6
  have h8 : ¬ p false 0 1 := fun t => c18931 h h1 t _x17 _x13 h6
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c1136 h h8 _x2 h7 t _x11 _x15 _x18 _x20)
  have h11 : ¬ p true 2 3 := fun t => c205 h h9 h4 t _x29 h2 h3
  have h12 : ¬ p false 2 3 := fun t => c18926 h t h10 _x9 h6 _x17
  exact c12 h h12 h11
theorem c20918 (_x9 : p false 1 4) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p false 0 2 := fun t => c20904 h t _x8 _x6
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c612 h _x6 h6 h0 _x9 h1 t
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c20911 h t _x9 _x8 _x6
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c18912 h _x9 _x6 t h10 h6
  have h12 : ¬ p false 4 6 := fun t => c20912 h t _x9 _x8 _x6
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c20915 h t _x9 _x8 _x6)
  have h15 : ¬ p false 1 6 := fun t => c616 h _x6 h6 h14 h1 _x9 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p false 2 4 := fun t => c20917 h t h15 h14 h12 h11 h7 _x9 h2 h4
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c165 h h3 t h4 h8 h13 h18
  have h20 : ¬ p true 0 3 := fun t => c217 h t h3 h18 h13 h16 h4
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h23 : ¬ p false 5 6 := fun t => c514 h _x6 h21 _x9 h1 h14 t
  have h24 : ¬ p false 2 3 := fun t => c18939 h t h1 h6 h10 h21
  have h25 : ¬ p false 2 5 := fun t => c18898 h h21 h1 h22 t h10
  exact c1567 h h2 h24 h17 h25 h15 h7 h12 h23
theorem c20919 (_x41 : p true 4 6) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c203 h t _x23 _x33 _x29 _x30 _x41
  have h1 : ¬ p true 4 5 := fun t => c20906 h _x33 _x32 _x41 t _x23 _x29
  exact c11779 h h1 h0 _x29
end A5.SevenCert
