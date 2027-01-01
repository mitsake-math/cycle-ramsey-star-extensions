import A5Seven099
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c21534 (_x21 : ¬ p false 5 6) (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 4 6 := fun t => c21441 h t
  have h3 : ¬ p false 3 6 := fun t => c21533 h t _x25 _x12
  have h4 : ¬ p true 2 4 := fun t => c21519 h t _x25 _x12
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c21521 h t _x25 _x12
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c21527 h t _x25 _x12)
  have h10 : ¬ p false 0 4 := fun t => c62 h t h7 h1 h9 _x12 h5
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c21529 h t _x25 _x12)
  have h12 : ¬ p true 4 5 := fun t => c21532 h t h11 h10 h9 h8 h5 h6 _x25
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c66 h t h7 h1 h13 h5 _x12
  have h15 : ¬ p false 0 2 := fun t => c64 h t h7 h1 h9 h0 h5
  have h16 : ¬ p true 1 3 := fun t => c21520 h t h5 h7
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c1112 h h15 h14 h10 h8 t h3 h2 _x21)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c21474 h h7 _x21 h3 t h8 h5 h13 h9 _x12)
  exact c814 h h19 h17 h9 h13 h5 h18
theorem c21535 (_x25 : p true 0 4) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 4 6 := fun t => c21441 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p true 0 1 := fun t => c21482 h t _x25 _x12
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c21519 h t _x25 _x12
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c21520 h t h6 h4
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c21521 h t _x25 _x12
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c21527 h t _x25 _x12)
  have h11 : ¬ p false 0 4 := fun t => c62 h t h4 h1 h10 _x12 h6
  have h12 : ¬ p false 0 2 := fun t => c64 h t h4 h1 h10 h2 h6
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c21529 h t _x25 _x12)
  have h14 : ¬ p true 4 5 := fun t => c21532 h t h13 h11 h10 h9 h6 h3 _x25
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c66 h t h4 h1 h15 h6 _x12
  have h17 : ¬ p false 3 6 := fun t => c21533 h t _x25 _x12
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21534 h t _x25 _x12)
  have h19 : ¬ p false 1 6 := fun t => c18986 h _x12 h18 t h2 h15
  have h20 : ¬ p false 2 6 := fun t => c804 h h1 h8 h2 h6 t h18
  exact c1116 h h12 h16 h11 h9 h19 h20 h17 h0
theorem c21536 (_x21 : p false 5 6) (_x19 : p false 4 5) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : ¬ p true 0 4 := fun t => c21535 h t _x12
  have h8 : ¬ p false 3 5 := fun t => c21390 h h7 _x19 _x12 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h11 : ¬ p false 0 3 := fun t => c19012 h h0 t _x12 h10 _x19
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c691 h h4 h12 h9 h3 t h2
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h7 t)
  have h15 : ¬ p false 0 2 := fun t => c68 h t h14 h0 _x19 h1 _x12
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p false 0 5 := fun t => c18927 h h0 h1 _x12 t h10
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p true 1 3 := fun t => c10284 h h18 t
  have h20 : ¬ p false 2 6 := fun t => c19915 h h7 _x21 _x19 t
  have h21 : ¬ p false 1 6 := fun t => c18986 h _x12 _x21 t h1 _x19
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h24 : ¬ p true 0 1 := fun t => c301 h h12 t h23 h22 h3 h9
  have h25 : ¬ p true 4 5 := fun t => c665 h h12 h16 h22 h2 t h9
  have h26 : ¬ p true 1 2 := fun t => c365 h h4 h12 h9 h3 t h23
  exact c1311 h h24 h26 h19 h6 h7 h13 h5 h25
theorem c21537 (_x36 : p true 2 6) (_x19 : p false 4 5) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : ¬ p false 5 6 := fun t => c21536 h t _x19 _x12
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 4 := fun t => c21535 h t _x12
  have h8 : ¬ p false 3 5 := fun t => c21390 h h7 _x19 _x12 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h11 : ¬ p false 0 3 := fun t => c19012 h h1 t _x12 h10 _x19
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c691 h h2 h12 h9 h4 t h3
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h7 t)
  have h15 : ¬ p false 0 2 := fun t => c68 h t h14 h1 _x19 h0 _x12
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p false 0 5 := fun t => c18927 h h1 h0 _x12 t h10
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p true 1 3 := fun t => c10284 h h18 t
  have h20 : ¬ p true 4 5 := fun t => c665 h h12 h16 _x36 h3 t h9
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c21012 h t h12 h20 h7 _x36 h6 h13 h9 h19)
  exact c21011 h h21 h4 h12 h20 h7 _x36 h6 h13 h16 h9 h19
theorem c21538 (_x19 : p false 4 5) (_x12 : p false 2 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : ¬ p true 0 4 := fun t => c21535 h t _x12
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c18927 h h2 h1 _x12 t h8
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c10284 h h10 t
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h7 t)
  have h14 : ¬ p false 3 5 := fun t => c21390 h h7 _x19 _x12 t
  have h15 : ¬ p false 0 2 := fun t => c68 h t h13 h2 _x19 h1 _x12
  have h16 : ¬ p false 0 3 := fun t => c19012 h h2 t _x12 h8 _x19
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h20 : ¬ p true 2 4 := fun t => c691 h h0 h19 h17 h3 t h4
  have h21 : ¬ p true 2 6 := fun t => c21537 h t _x19 _x12
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h23 : ¬ p false 3 6 := fun t => c17706 h h8 t h1 h12 h22
  have h24 : ¬ p false 1 6 := fun t => c860 h t h2 _x19 h1 _x12 h22
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h27 : ¬ p true 0 1 := fun t => c305 h h18 t h26 h25 h17 h3
  have h28 : ¬ p true 4 5 := fun t => c653 h h19 h18 h3 t h4 h25
  have h29 : ¬ p true 1 2 := fun t => c319 h h10 h18 t h26 h25 h17
  exact c1311 h h27 h29 h11 h6 h7 h20 h5 h28
theorem c21539 (_x15 : p false 2 6) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c21342 h t
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : ¬ p false 4 6 := fun t => c21441 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h8 : ¬ p false 4 5 := fun t => c21538 h t _x12
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c21535 h t _x12
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c18927 h h4 h3 _x12 t h11
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 1 3 := fun t => c10284 h h13 t
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h10 t)
  have h17 : ¬ p false 3 6 := fun t => c17706 h h11 t h3 h15 _x15
  have h18 : ¬ p false 1 6 := fun t => c178 h h11 h16 t _x15 _x12 h3
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c1869 h h12 h0 t h8 h1 h18 h17 h2)
  have h22 : ¬ p false 2 4 := fun t => c62 h h11 h16 h4 h21 _x12 t
  have h23 : ¬ p false 0 2 := fun t => c18994 h h4 h3 t h21 h11
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h26 : ¬ p true 3 5 := fun t => c643 h h13 h25 h24 h5 h19 t
  have h27 : ¬ p true 0 3 := fun t => c703 h h13 t h19 h5 h24 h6
  have h28 : ¬ p true 0 1 := fun t => c423 h h13 t h20 h5 h24 h6
  have h29 : ¬ p true 1 2 := fun t => c501 h h7 h13 h9 h24 t h20
  have h30 : ¬ p true 1 4 := fun t => c497 h h7 h13 h6 h24 t h20
  exact c21484 h h27 h30 h13 h26 h29 h9 h24 h28
theorem c21540 (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x26 : p true 0 5) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c21386 h _x32 _x38 _x24 _x26 _x34 _x23 t _x40 _x36)
  have h3 : ¬ p true 1 4 := fun t => c459 h _x26 _x23 _x36 _x32 t _x40
  have h4 : ¬ p true 0 1 := fun t => c425 h _x23 t _x32 h0 _x40 h1
  exact c21139 h h4 _x38 h2 h3 _x40 _x26 _x34 _x24
theorem c21541 (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 1 5 := fun t => c19482 h t
  have h4 : ¬ p true 0 4 := fun t => c21535 h t _x12
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c18927 h h0 h1 _x12 t h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c21539 h t _x12
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 4 5 := fun t => c21538 h t _x12
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h13 : ¬ p false 0 2 := fun t => c17407 h h4 h12 t
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c21540 h t _x38 h14 h11 h9 h7 _x24 _x34
  have h16 : ¬ p true 2 3 := fun t => c21139 h _x22 _x38 t _x30 h11 h7 _x34 _x24
  exact c1246 h _x22 _x30 h3 h15 _x24 h16 h2 _x38
theorem c21542 (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h7 : ¬ p true 0 4 := fun t => c21535 h t _x12
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c18927 h h0 h1 _x12 t h8
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 2 6 := fun t => c21539 h t _x12
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p false 4 5 := fun t => c21538 h t _x12
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h16 : ¬ p false 0 2 := fun t => c17407 h h7 h15 t
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c21540 h t _x38 h17 h14 h12 h10 _x24 _x34
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c21541 h t _x22 _x38 _x34 _x24 _x12)
  have h20 : ¬ p true 1 2 := fun t => c495 h h6 h10 h2 t h19 h3
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c1251 h _x22 h20 h5 h18 _x24 t h4 _x38)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c1248 h _x22 h20 h5 h18 _x24 h4 _x38 t)
  exact c739 h h6 h10 h14 _x34 h21 h22
theorem c21543 (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 4 6 := fun t => c21441 h t
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h6 : ¬ p true 0 4 := fun t => c21535 h t _x12
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : ¬ p false 0 2 := fun t => c17407 h h6 h7 t
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p false 2 6 := fun t => c21539 h t _x12
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 4 5 := fun t => c21538 h t _x12
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h15 : ¬ p false 0 5 := fun t => c18927 h h3 h0 _x12 t h14
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 1 3 := fun t => c10284 h h16 t
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h6 t)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h20 : ¬ p false 2 4 := fun t => c62 h h14 h18 h3 h19 _x12 t
  have h21 : ¬ p true 1 6 := fun t => c21540 h t _x38 h9 h13 h11 h16 _x24 _x34
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 5 6 := fun t => c546 h h14 h18 h22 t h19 h0
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c21542 h t _x38 _x34 _x24 _x12)
  have h26 : p true 1 2 := Classical.byContradiction (fun t => c16314 h h19 _x24 h2 h21 h20 h4 h22 h3 t h17 h11 h1 h6 h25)
  exact c385 h h16 h25 h26 _x34 h5 h24
theorem c21544 (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 0 4 := fun t => c21535 h t _x12
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : ¬ p false 0 2 := fun t => c17407 h h6 h7 t
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p false 2 6 := fun t => c21539 h t _x12
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 4 5 := fun t => c21538 h t _x12
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h15 : ¬ p false 0 5 := fun t => c18927 h h1 h0 _x12 t h14
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 1 3 := fun t => c10284 h h16 t
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h6 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c21543 h t _x34 _x24 _x12)
  have h20 : ¬ p true 2 3 := fun t => c627 h h4 h9 t h19 h13 h2
  have h21 : ¬ p true 3 6 := fun t => c643 h h16 h9 _x34 h2 t h19
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : ¬ p false 5 6 := fun t => c534 h h14 h18 h1 t h22 h0
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h25 : p true 1 2 := Classical.byContradiction (fun t => c20966 h t h16 h9 h20 h24 h21 h13 _x34 _x24 h11)
  have h26 : ¬ p true 0 1 := fun t => c16157 h h4 h19 h13 h1 h25 h17 h11 h3 h6 t
  have h27 : ¬ p true 1 4 := fun t => c495 h h4 h16 h3 h25 t h2
  exact c14159 h h13 h3 h20 h26 _x34 h27 h9 _x24 h2 h16 h11 h4 h5 h25
theorem c21545 (_x24 : ¬ p true 0 3) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 4 6 := fun t => c21441 h t
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h5 : ¬ p false 2 6 := fun t => c21539 h t _x12
  have h6 : ¬ p false 4 5 := fun t => c21538 h t _x12
  have h7 : ¬ p true 0 4 := fun t => c21535 h t _x12
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c18927 h h4 h0 _x12 t h8
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c10284 h h10 t
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h7 t)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h15 : ¬ p true 2 4 := fun t => c21544 h t _x24 _x12
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c18168 h h9 h3 _x12 h1 h5 t h13 h8 h16 h2 h6)
  exact c16290 h _x12 h14 h3 h16 h17 h4 h12 h5 h2 h8
theorem c21546 (_x13 : p false 2 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : ¬ p false 4 6 := fun t => c21441 h t
  have h5 : ¬ p false 2 6 := fun t => c21539 h t _x12
  have h6 : ¬ p false 4 5 := fun t => c21538 h t _x12
  have h7 : ¬ p true 0 4 := fun t => c21535 h t _x12
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c18927 h h1 h0 _x12 t h8
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h7 t)
  have h11 : ¬ p false 3 5 := fun t => c62 h h8 h10 h1 t _x12 _x13
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c18168 h h9 h4 _x12 h3 h5 t h10 h8 _x13 h2 h6)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c1868 h h9 h2 h11 h6 h3 h5 t h4)
  exact c182 h h8 h10 h12 h13 _x12 _x13
theorem c21547 (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : ¬ p true 0 4 := fun t => c21535 h t _x12
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c21545 h t _x12)
  have h10 : ¬ p false 2 4 := fun t => c21546 h t _x12
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c691 h h0 h9 t h1 h11 h4
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c18994 h h2 h3 t h13 h8
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h7 t)
  have h17 : ¬ p false 0 5 := fun t => c18927 h h2 h3 _x12 t h8
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c703 h h18 h9 t h4 h11 h1
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 5 6 := fun t => c534 h h8 h16 h2 t h20 h3
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : ¬ p false 4 5 := fun t => c21538 h t _x12
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h25 : ¬ p true 2 3 := fun t => c675 h h0 h9 t h1 h24 h4
  have h26 : ¬ p false 2 6 := fun t => c21539 h t _x12
  have h27 : p true 2 6 := Classical.byContradiction (fun t => c15 h h26 t)
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c21353 h t _x22 h25 h22 h12 h24 h15 h19)
  have h29 : ¬ p true 1 4 := fun t => c459 h h18 h15 h27 h28 t h24
  have h30 : ¬ p true 1 2 := fun t => c439 h h18 h15 t h28 h4 h24
  exact c1257 h _x22 h30 h29 h6 h25 h5 h12 h19
theorem c21548 (_x12 : p false 2 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 0 4 := fun t => c21535 h t _x12
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h5 t)
  have h8 : ¬ p false 0 5 := fun t => c18927 h h1 h0 _x12 t h6
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p false 4 5 := fun t => c21538 h t _x12
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c21545 h t _x12)
  have h13 : ¬ p true 2 3 := fun t => c675 h h4 h12 t h2 h11 h3
  have h14 : ¬ p false 2 4 := fun t => c21546 h t _x12
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c703 h h9 h12 t h3 h15 h2
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c534 h h6 h7 h1 t h17 h0
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c21547 h t _x12)
  have h21 : ¬ p true 1 6 := fun t => c423 h h9 h20 t h3 h15 h2
  have h22 : ¬ p true 1 2 := fun t => c385 h h9 h20 t h15 h3 h19
  exact c16303 h h19 h13 _x12 h12 h3 h21 h15 h4 h22 h2 h6 h20
theorem c21549 (_x33 : ¬ p true 2 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c21548 h t
  exact c12 h h0 _x33
theorem c21550 (_x23 : p true 0 2) (_x26 : p true 0 5) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h8 : ¬ p false 0 6 := fun t => c21125 h t
  have h9 : ¬ p false 4 6 := fun t => c21441 h t
  have h10 : ¬ p true 1 2 := fun t => c387 h h3 _x22 t h4 _x40 h5
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h12 : ¬ p true 0 3 := fun t => c675 h h3 t h0 h4 _x40 h5
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p true 3 6 := fun t => c631 h _x26 _x23 h0 t h5 _x40
  have h15 : ¬ p true 1 6 := fun t => c425 h _x23 _x22 t h5 _x40 h4
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c1238 h h10 t h2 h15 h12 h1 _x38 h14)
  have h19 : ¬ p true 2 6 := fun t => c399 h h3 _x22 h18 _x40 h4 t
  have h20 : ¬ p true 5 6 := fun t => c405 h _x23 _x22 h18 h5 t h4
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : ¬ p false 0 5 := fun t => c18923 h h6 h16 h13 t h21
  have h24 : ¬ p false 4 5 := fun t => c18953 h h6 h16 h7 h21 t
  have h25 : ¬ p false 0 2 := fun t => c340 h h13 t h21 h17 h6 h11
  have h26 : ¬ p false 2 4 := fun t => c856 h h17 h6 h11 h7 t h21
  have h27 : ¬ p false 1 4 := fun t => c18981 h h22 h7 h11 h21 t
  have h28 : ¬ p false 0 1 := fun t => c18985 h h22 h13 t h21 h11
  exact c1024 h h28 h25 h23 h8 h27 h26 h24 h9
theorem c21551 (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c20878 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 5 6 := fun t => c18982 h h1 _x3 h3 t h2
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p true 1 6 := fun t => c17898 h _x38 h5 _x39 t _x28 h0 h6 _x22 _x23 _x29 _x36
  have h10 : ¬ p false 1 6 := fun t => c340 h _x3 h2 h8 t h1 h7
  exact c11 h h10 h9
theorem c21552 (_x26 : p true 0 5) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : ¬ p true 1 2 := fun t => c387 h h0 _x22 t h3 _x40 h2
  have h7 : ¬ p true 0 3 := fun t => c675 h h0 t h1 h3 _x40 h2
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h10 : ¬ p true 0 2 := fun t => c21550 h t _x26 _x22 _x38 _x40
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h8 h11)
  have h13 : ¬ p true 3 6 := fun t => c723 h h0 h12 _x40 h3 h1 t
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c21551 h t h13 h10 h9 h6 _x22 _x38 h8)
  have h15 : ¬ p true 1 4 := fun t => c403 h _x26 _x22 t h2 h14 h3
  have h16 : ¬ p true 1 6 := fun t => c421 h h12 _x22 t h14 h3 _x40
  exact c1238 h h6 h15 h5 h16 h7 h4 _x38 h13
theorem c21553 (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : ¬ p true 0 3 := fun t => c675 h h4 t h3 h5 _x40 h1
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c21552 h t _x22 _x38 _x40
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c18922 h h0 h2 t h7 h9
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c155 h h4 _x22 t h3 h11 h1
  have h13 : ¬ p true 1 2 := fun t => c387 h h4 _x22 t h5 _x40 h1
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h7 h15)
  have h17 : ¬ p false 1 4 := fun t => c18932 h h14 h2 t h15 h9
  have h18 : ¬ p true 3 6 := fun t => c723 h h4 h16 _x40 h5 h3 t
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c21551 h t h18 _x23 h12 h13 _x22 _x38 h7)
  exact c399 h h4 _x22 h19 _x40 h5 h20
theorem c21554 (_x36 : p true 2 6) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 4 6 := fun t => c21441 h t
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c21553 h t _x22 _x38 _x40)
  have h11 : ¬ p true 1 6 := fun t => c425 h h10 _x22 t h1 _x40 h8
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p true 0 3 := fun t => c675 h h7 t h9 h8 _x40 h1
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p true 0 5 := fun t => c21552 h t _x22 _x38 _x40
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c18922 h h4 h0 t h14 h16
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 1 3 := fun t => c155 h h7 _x22 t h9 h18 h1
  have h20 : ¬ p true 1 2 := fun t => c387 h h7 _x22 t h8 _x40 h1
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h22 : ¬ p true 1 4 := fun t => c399 h h7 _x22 t _x40 h8 _x36
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c16314 h h21 h13 h3 h11 h17 h7 h12 h4 h20 h19 _x36 h2 t _x22)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c1238 h h20 h22 h6 h11 h13 h5 _x38 t)
  exact c723 h h7 h23 _x40 h8 h9 h24
theorem c21555 (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h6 : ¬ p false 2 5 := fun t => c21342 h t
  have h7 : ¬ p false 4 6 := fun t => c21441 h t
  have h8 : ¬ p false 2 3 := fun t => c21548 h t
  have h9 : ¬ p false 0 6 := fun t => c21125 h t
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h11 : ¬ p true 0 3 := fun t => c675 h h1 t h2 h3 _x40 h4
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p true 0 5 := fun t => c21552 h t _x22 _x38 _x40
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c18922 h h5 h0 t h12 h14
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 1 3 := fun t => c155 h h1 _x22 t h2 h16 h4
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h17)
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c21553 h t _x22 _x38 _x40)
  have h20 : ¬ p true 1 6 := fun t => c425 h h19 _x22 t h4 _x40 h3
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p true 2 6 := fun t => c21554 h t _x22 _x38 _x40
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h24 : ¬ p false 3 6 := fun t => c18923 h h5 t h12 h14 h23
  have h25 : ¬ p false 0 2 := fun t => c338 h h14 t h23 h21 h18 h10
  have h26 : ¬ p false 5 6 := fun t => c18940 h h12 t h23 h18 h14
  exact c1568 h h25 h8 h15 h6 h9 h24 h7 h26
theorem c21556 (_x32 : ¬ p true 1 6) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 4 6 := fun t => c21441 h t
  have h4 : ¬ p false 2 3 := fun t => c21548 h t
  have h5 : ¬ p false 0 6 := fun t => c21125 h t
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h9 : ¬ p true 3 4 := fun t => c20878 h t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h11 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h14 : ¬ p true 0 3 := fun t => c675 h h0 t h8 h7 _x40 h10
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c18985 h t h15 h12 _x15 h13
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h19 : ¬ p false 0 2 := fun t => c340 h h15 t _x15 h18 h1 h13
  have h20 : ¬ p false 2 4 := fun t => c856 h h18 h1 h13 h6 t _x15
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c1568 h h19 h4 h20 h2 h5 t h3 h16)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h24 : ¬ p false 0 5 := fun t => c18908 h h22 _x15 h13 t h12
  have h25 : ¬ p false 0 4 := fun t => c17706 h t h22 h6 _x8 _x15
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c5 h h24 t)
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c4 h h25 t)
  have h28 : ¬ p true 3 6 := fun t => c631 h h26 h21 h8 t h10 _x40
  have h29 : ¬ p true 1 2 := fun t => c12637 h h17 _x32 h26 h23 h7 h9 h8 h27 h21 h10 t
  exact c21508 h h28 h17 h14 h29 _x32 h23 h11 h27
theorem c21557 (_x11 : p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p false 2 5 := fun t => c21342 h t
  have h4 : ¬ p false 4 6 := fun t => c21441 h t
  have h5 : ¬ p false 2 3 := fun t => c21548 h t
  have h6 : ¬ p false 0 6 := fun t => c21125 h t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h10 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h13 : ¬ p true 0 3 := fun t => c675 h h8 t h9 h7 _x40 h0
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c18985 h t h14 h11 _x15 h12
  have h16 : ¬ p false 0 2 := fun t => c340 h h14 t _x15 _x11 h1 h12
  have h17 : ¬ p false 2 4 := fun t => c856 h _x11 h1 h12 h2 t _x15
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c1568 h h16 h5 h17 h3 h6 t h4 h15)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h21 : ¬ p true 1 4 := fun t => c455 h h8 h18 h7 _x40 t _x32
  have h22 : ¬ p false 0 5 := fun t => c18908 h h19 _x15 h12 t h11
  have h23 : ¬ p true 0 5 := fun t => c21139 h h10 _x38 h9 h21 _x40 t h20 h13
  exact c5 h h22 h23
theorem c21558 (_x2 : p false 0 2) (_x15 : p false 2 6) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h5 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : ¬ p true 0 3 := fun t => c675 h h2 t h4 h3 _x40 h0
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h9 _x2)
  have h11 : ¬ p false 3 6 := fun t => c292 h _x2 h6 h1 h7 t _x15
  have h12 : ¬ p true 3 6 := fun t => c723 h h2 h10 _x40 h3 h4 t
  exact c18 h h11 h12
theorem c21559 (_x13 : p false 2 4) (_x15 : p false 2 6) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h5 : ¬ p false 0 2 := fun t => c21558 h t _x15 _x38 _x40
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h10 : ¬ p true 0 3 := fun t => c675 h h2 t h4 h3 _x40 h0
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c19003 h h1 h11 t h9 _x13
  have h13 : ¬ p false 3 6 := fun t => c21525 h _x15 t h6 _x40 h11 _x13 h8
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  exact c723 h h2 h14 _x40 h3 h4 h15
theorem c21560 (_x15 : p false 2 6) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : ¬ p false 2 5 := fun t => c21342 h t
  have h5 : ¬ p false 2 3 := fun t => c21548 h t
  have h6 : ¬ p false 4 6 := fun t => c21441 h t
  have h7 : ¬ p false 0 6 := fun t => c21125 h t
  have h8 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h11 : ¬ p true 0 3 := fun t => c675 h h2 t h1 h0 _x40 h3
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c18985 h t h12 h9 _x15 h10
  have h14 : ¬ p false 0 2 := fun t => c21558 h t _x15 _x38 _x40
  have h15 : ¬ p false 2 4 := fun t => c21559 h t _x15 _x38 _x40
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c1568 h h14 h5 h15 h4 h7 t h6 h13)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c1569 h h14 h5 h15 h4 h7 t h6 h13)
  have h18 : ¬ p false 0 5 := fun t => c18908 h h16 _x15 h10 t h9
  have h19 : ¬ p true 1 6 := fun t => c21557 h h17 t _x15 _x38 _x40
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h21 : ¬ p false 1 3 := fun t => c21556 h h19 t _x15 _x38 _x40
  have h22 : ¬ p true 1 3 := fun t => c10284 h h20 t
  exact c8 h h21 h22
theorem c21561 (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h7 : ¬ p true 0 3 := fun t => c675 h h3 t h0 h1 _x40 h2
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c21139 h h6 _x38 h0 t _x40 _x26 _x34 h7)
  have h9 : ¬ p true 3 6 := fun t => c631 h _x26 _x23 h0 t h2 _x40
  have h10 : ¬ p true 1 2 := fun t => c495 h h3 _x26 h1 t h8 h2
  exact c1248 h h6 h10 h5 _x32 h7 h4 _x38 h9
theorem c21562 (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x11 : p false 1 6) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h3 : ¬ p true 3 4 := fun t => c20878 h t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h7 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h8 : ¬ p true 0 3 := fun t => c675 h h6 t h2 h5 _x40 h4
  have h9 : ¬ p true 0 5 := fun t => c21561 h t _x32 _x23 _x34 _x38 _x40
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c600 h h10 t h0 _x18 _x11 h1
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c723 h h6 h12 _x40 h5 h2 t
  have h14 : ¬ p true 1 2 := fun t => c14304 h _x40 h5 h7 h8 h4 _x34 h12 _x42 h6 h3 t
  exact c21508 h h13 _x42 h8 h14 _x32 _x34 h7 h12
theorem c21563 (_x42 : p true 5 6) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x11 : p false 1 6) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : ¬ p false 2 6 := fun t => c21560 h t _x38 _x40
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h10 : ¬ p true 0 3 := fun t => c675 h h3 t h0 h2 _x40 h1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c21562 h t _x42 _x18 _x23 _x34 _x11 _x38 _x40)
  have h12 : ¬ p true 1 4 := fun t => c455 h h3 _x23 h2 _x40 t h11
  have h13 : ¬ p true 0 5 := fun t => c21540 h h11 _x38 _x23 _x40 h7 t h10 _x34
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h16 : ¬ p false 0 4 := fun t => c592 h h15 t h14 _x11 _x18 h9
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c723 h h3 h17 _x40 h2 h0 t
  have h19 : ¬ p true 1 2 := fun t => c14304 h _x40 h2 h8 h10 h1 _x34 h17 _x42 h3 h4 t
  exact c1258 h h8 h19 h12 h5 h10 h4 _x38 h18
theorem c21564 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c21540 h t _x38 _x23 _x40 _x36 _x26 _x24 _x34
  exact c21561 h _x26 h0 _x23 _x34 _x38 _x40
theorem c21565 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x34 : p true 2 4) (_x11 : p false 1 6) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h5 : ¬ p false 4 6 := fun t => c21441 h t
  have h6 : ¬ p false 2 3 := fun t => c21548 h t
  have h7 : ¬ p false 2 5 := fun t => c21342 h t
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h9 : ¬ p true 0 3 := fun t => c675 h h2 t h1 h0 _x40 h3
  have h10 : ¬ p false 2 6 := fun t => c21560 h t _x38 _x40
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h13 : ¬ p true 0 5 := fun t => c21564 h t h12 _x38 _x40 h11 _x34 h9
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h18 : ¬ p true 5 6 := fun t => c21563 h t _x18 h12 _x34 _x11 _x38 _x40
  have h19 : ¬ p false 0 4 := fun t => c600 h h14 t h8 _x18 _x11 h4
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c20381 h h19 h5 _x11 h7 h16 h10 h6 _x2 t h14 _x18)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  exact c564 h h14 h17 h8 h20 _x11 h21
theorem c21566 (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c21342 h t
  have h1 : ¬ p false 4 6 := fun t => c21441 h t
  have h2 : ¬ p false 2 3 := fun t => c21548 h t
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h12 : ¬ p false 3 6 := fun t => c21565 h t _x2 h8 _x11 _x38 _x40
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1568 h _x2 h2 _x13 h0 h3 h12 h1 t)
  have h15 : ¬ p true 0 4 := fun t => c723 h h4 t _x40 h5 h6 h13
  have h16 : ¬ p false 0 4 := fun t => c546 h t h10 _x11 h14 h11 h7
  exact c4 h h16 h15
theorem c21567 (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c21342 h t
  have h1 : ¬ p false 4 6 := fun t => c21441 h t
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h8 : ¬ p false 2 6 := fun t => c21560 h t _x38 _x40
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h13 : ¬ p true 0 3 := fun t => c675 h h4 t h2 h7 _x40 h3
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c21566 h t _x13 _x11 _x38 _x40)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h14 h16)
  have h18 : ¬ p false 5 6 := fun t => c18983 h h14 h12 _x11 t h16
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c5002 h t h1 h0 h8 h14 h16 h11)
  have h20 : ¬ p true 3 6 := fun t => c723 h h4 h17 _x40 h7 h2 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h22 : ¬ p false 0 5 := fun t => c18937 h h12 h19 h16 _x11 t
  have h23 : ¬ p true 1 2 := fun t => c14304 h _x40 h7 h10 h13 h3 h15 h17 h21 h4 h5 t
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c1258 h h10 h23 t h6 h13 h5 _x38 h20)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c1248 h h10 h23 h6 t h13 h5 _x38 h20)
  exact c473 h h24 h17 h25 h26 h9 h7
theorem c21568 (_x13 : p false 2 4) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h6 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h9 : ¬ p true 0 3 := fun t => c675 h h3 t h5 h4 _x40 h0
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c19003 h h1 h10 t h8 _x13
  have h12 : ¬ p false 0 5 := fun t => c18922 h h1 h2 _x13 h10 t
  have h13 : ¬ p false 0 2 := fun t => c64 h t h7 h1 h8 h2 _x13
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h17 : ¬ p true 3 6 := fun t => c723 h h3 h14 _x40 h4 h5 t
  exact c21528 h h17 _x40 h9 h16 h15 _x13 h6 h14
theorem c21569 (_x2 : ¬ p false 0 2) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : ¬ p false 2 3 := fun t => c21548 h t
  have h4 : ¬ p false 0 6 := fun t => c21125 h t
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h9 : ¬ p false 4 6 := fun t => c21441 h t
  have h10 : ¬ p false 2 4 := fun t => c21568 h t _x38 _x40
  have h11 : ¬ p false 1 6 := fun t => c21567 h h10 t _x38 _x40
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c795 h h12 t h1 h5 _x40 h0
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h16 : ¬ p false 2 6 := fun t => c21560 h t _x38 _x40
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h20 : ¬ p true 0 3 := fun t => c675 h h6 t h1 h5 _x40 h0
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c1571 h _x2 h3 h10 h2 h4 h11 t h9)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c1569 h _x2 h3 h10 h2 h4 h11 h9 t)
  have h25 : ¬ p true 0 5 := fun t => c21564 h t h22 _x38 _x40 h17 h15 h20
  have h26 : ¬ p true 1 4 := fun t => c455 h h6 h22 h5 _x40 t h12
  have h27 : ¬ p false 0 4 := fun t => c534 h t h19 h8 h24 h23 h7
  have h28 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h25)
  have h29 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h26)
  exact c20511 h h24 h9 h16 h28 h21 h27 h29 h19 h14 h23
theorem c21570 (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 4 6 := fun t => c21441 h t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : ¬ p false 0 6 := fun t => c21125 h t
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h11 : ¬ p true 0 3 := fun t => c675 h h9 t h3 h8 _x40 h0
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h14 : ¬ p true 0 1 := fun t => c21555 h t _x38 _x40
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c21560 h t _x38 _x40
  have h17 : ¬ p false 2 4 := fun t => c21568 h t _x38 _x40
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p false 1 6 := fun t => c21567 h h17 t _x38 _x40
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c21569 h t _x38 _x40)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h12 h21)
  have h23 : ¬ p false 4 5 := fun t => c18952 h h4 h10 t h21 h12
  have h24 : ¬ p false 0 4 := fun t => c18994 h h4 h10 h21 h13 t
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c5002 h t h2 h1 h16 h12 h21 h15)
  have h26 : ¬ p true 3 6 := fun t => c723 h h9 h22 _x40 h8 h3 t
  have h27 : ¬ p true 1 2 := fun t => c485 h h9 h22 _x40 h8 t h20
  have h28 : ¬ p false 5 6 := fun t => c18982 h h4 h12 h25 t h21
  have h29 : p true 1 4 := Classical.byContradiction (fun t => c1258 h h14 h27 t h6 h11 h5 _x38 h26)
  have h30 : p false 1 4 := Classical.byContradiction (fun t => c1830 h h24 t h17 h23 h7 h19 h16 h28)
  have h31 : ¬ p true 0 5 := fun t => c497 h h9 t h8 h18 h29 h20
  have h32 : ¬ p false 0 5 := fun t => c18932 h h13 h10 h30 h21 t
  exact c5 h h32 h31
theorem c21571 (_x40 : p true 4 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h7 : ¬ p true 0 3 := fun t => c675 h h5 t h3 h6 _x40 h0
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c21570 h t _x40)
  have h10 : ¬ p true 0 2 := fun t => c627 h h5 t h3 h9 _x40 h0
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h8 h11)
  have h13 : ¬ p true 3 6 := fun t => c723 h h5 h12 _x40 h6 h3 t
  have h14 : ¬ p true 2 6 := fun t => c725 h h5 h12 _x40 h9 h3 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : ¬ p false 5 6 := fun t => c18982 h h1 h8 h15 t h11
  have h18 : ¬ p false 0 5 := fun t => c18923 h h1 h15 h8 t h16
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h21 : ¬ p true 2 4 := fun t => c707 h h5 h12 t h3 h9 h19
  have h22 : ¬ p true 1 3 := fun t => c10284 h h20 t
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h22)
  have h25 : p true 1 2 := Classical.byContradiction (fun t => c1455 h h10 t h21 h14 h7 h22 h2 h13)
  have h26 : ¬ p true 1 6 := fun t => c381 h h5 h20 h9 h3 h25 t
  have h27 : ¬ p false 1 6 := fun t => c13718 h h8 h11 h6 h23 h20 t h16 h5 h4 h24 h25
  exact c11 h h27 h26
theorem c21572 (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c21571 h t
  exact c19 h _x19 h0
theorem c21573 (_x25 : p true 0 4) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : ¬ p false 4 6 := fun t => c21441 h t
  have h4 : ¬ p false 2 5 := fun t => c21342 h t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h8 : ¬ p true 3 6 := fun t => c729 h _x26 _x25 h1 t h0 h2
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c12544 h _x38 h4 t _x25 _x2 _x1 h3)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  exact c18953 h h6 h10 h5 h9 h7
theorem c21574 (_x1 : p false 0 1) (_x11 : ¬ p false 1 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h5 : ¬ p true 4 5 := fun t => c21571 h t
  have h6 : ¬ p true 3 4 := fun t => c20878 h t
  have h7 : ¬ p true 1 5 := fun t => c19482 h t
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h9 : ¬ p false 2 5 := fun t => c21342 h t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h11 : ¬ p false 0 3 := fun t => c18952 h h8 h3 h10 _x2 t
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h14 : ¬ p true 1 2 := fun t => c365 h h1 h12 _x38 h2 t h13
  have h15 : ¬ p true 2 4 := fun t => c691 h h1 h12 _x38 h2 t h0
  have h16 : ¬ p false 3 5 := fun t => c64 h _x2 _x1 h8 t h3 _x13
  have h17 : ¬ p true 1 3 := fun t => c21520 h t _x13 _x1
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c18933 h t h3 _x2 h18 h10
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 0 4 := fun t => c21573 h t h20 _x1 _x2 _x38
  have h22 : ¬ p true 5 6 := fun t => c21410 h h12 h5 h13 h21 t h4 h16
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1311 h t h14 h17 h7 h21 h15 h6 h5)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c16260 h _x13 h16 _x11 h8 h14 h17 t h9 h21 h23)
  exact c19915 h h21 h24 h10 h25
theorem c21575 (_x11 : ¬ p false 1 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h7 : ¬ p false 0 3 := fun t => c18952 h h0 h5 h6 _x2 t
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c691 h h2 h8 _x38 h4 t h1
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h11 : ¬ p false 0 1 := fun t => c21574 h t _x11 _x2 _x13 _x38
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h11)
  have h14 : ¬ p true 5 6 := fun t => c21424 h h12 h10 h6 t h3 _x38
  have h15 : ¬ p true 2 6 := fun t => c301 h h8 h12 h10 t h4 _x38
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : ¬ p true 1 3 := fun t => c21477 h h16 h9 t h13
  have h19 : ¬ p false 1 3 := fun t => c18989 h h16 h5 h6 h17 t
  exact c8 h h19 h18
theorem c21576 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h6 : ¬ p true 2 4 := fun t => c691 h h0 _x24 _x38 h2 t h3
  have h7 : ¬ p true 5 6 := fun t => c677 h _x25 _x24 h1 h2 t h3
  have h8 : ¬ p true 2 6 := fun t => c693 h _x25 _x24 _x38 h2 t h3
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : ¬ p true 1 3 := fun t => c21477 h h9 h6 t _x25
  have h12 : ¬ p false 1 3 := fun t => c18989 h h9 h4 h5 h10 t
  exact c8 h h12 h11
theorem c21577 (_x2 : p false 0 2) (_x13 : p false 2 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h7 : ¬ p true 4 5 := fun t => c21571 h t
  have h8 : ¬ p false 0 3 := fun t => c18952 h h4 h3 h5 _x2 t
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c691 h h1 h9 _x38 h0 t h2
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c21575 h t _x2 _x13 _x38)
  have h12 : ¬ p true 0 4 := fun t => c21576 h t h9 _x38
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h12 t)
  have h15 : ¬ p false 3 5 := fun t => c18994 h h4 h3 _x2 t h13
  have h16 : ¬ p false 5 6 := fun t => c18972 h h13 t h11 _x2 h5
  have h17 : ¬ p false 2 6 := fun t => c460 h h13 _x2 t h11 h4 h5
  have h18 : ¬ p true 1 3 := fun t => c21520 h t _x13 h14
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c21012 h t h9 h7 h12 h20 h19 h10 _x38 h18)
  exact c21410 h h9 h7 h21 h12 h19 h6 h15
theorem c21578 (_x22 : p true 0 1) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c21571 h t
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : ¬ p true 1 5 := fun t => c19482 h t
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h4 : ¬ p true 1 6 := fun t => c305 h _x23 _x22 t _x39 _x38 h1
  have h5 : ¬ p true 1 2 := fun t => c267 h h3 _x22 t h1 _x38 _x39
  exact c16278 h _x34 h2 _x23 h0 h4 _x38 h3 h5 _x29 h1 _x25
theorem c21579 (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x13 : p false 2 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : ¬ p true 4 5 := fun t => c21571 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : ¬ p true 3 4 := fun t => c20878 h t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h9 : ¬ p false 0 2 := fun t => c21577 h t _x13 _x38
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c691 h h8 _x24 _x38 h7 t h0
  have h12 : ¬ p true 5 6 := fun t => c21361 h _x25 _x29 _x24 _x36 h1 h10 h4 t _x38
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c18891 h h2 t h13 _x13 h3
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c21578 h t h15 h11 _x25 _x29 h10 _x38
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c1311 h h16 t _x29 h5 _x25 h11 h6 h4)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c1296 h h16 _x29 h5 t _x25 h11 h6 h4)
  exact c365 h h8 _x24 _x38 h7 h17 h18
theorem c21580 (_x32 : p true 1 6) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h3 : ¬ p true 4 5 := fun t => c21571 h t
  have h4 : ¬ p true 3 4 := fun t => c20878 h t
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : ¬ p true 2 4 := fun t => c735 h h1 _x26 _x38 h2 t h0
  have h7 : ¬ p true 1 2 := fun t => c381 h h1 _x26 _x38 h2 t _x32
  have h8 : ¬ p true 0 1 := fun t => c299 h _x26 t _x32 _x36 h2 _x38
  exact c1311 h h8 h7 _x29 h5 _x25 h6 h4 h3
theorem c21581 (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : ¬ p true 3 4 := fun t => c20878 h t
  have h3 : ¬ p true 4 5 := fun t => c21571 h t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h5 : ¬ p true 1 5 := fun t => c19482 h t
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h10 : ¬ p true 1 3 := fun t => c21520 h t _x13 _x1
  have h11 : ¬ p false 0 2 := fun t => c21577 h t _x13 _x38
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c21579 h t _x25 _x36 h10 _x13 _x38
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c18922 h h0 h6 _x13 h14 t
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c735 h h9 h16 _x38 h8 t h1
  have h18 : ¬ p true 1 6 := fun t => c21580 h t h16 _x25 _x36 h10 _x38
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1296 h t h10 h5 h18 _x25 h17 h2 h3)
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c16278 h h17 h5 h12 h3 h18 _x38 h9 t h10 h4 _x25)
  have h22 : ¬ p false 5 6 := fun t => c548 h h14 _x1 h19 t h7 h6
  have h23 : ¬ p true 5 6 := fun t => c263 h h9 h20 h21 h8 _x38 t
  exact c21 h h22 h23
theorem c21582 (_x36 : p true 2 6) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h4 : ¬ p true 4 5 := fun t => c21571 h t
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : ¬ p true 1 3 := fun t => c21520 h t _x13 _x1
  have h8 : ¬ p false 0 2 := fun t => c21577 h t _x13 _x38
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c21581 h t _x36 _x1 _x13 _x38)
  have h11 : ¬ p true 5 6 := fun t => c21423 h h2 h0 h10 t h3 _x38
  have h12 : ¬ p true 0 3 := fun t => c693 h h10 t _x38 h1 _x36 h2
  have h13 : ¬ p true 3 6 := fun t => c649 h h10 h9 h1 _x38 t h2
  have h14 : ¬ p true 0 5 := fun t => c727 h t h10 h2 _x36 h3 _x38
  exact c1699 h h12 h7 h5 h13 h14 h6 h4 h11
theorem c21583 (_x5 : p false 0 5) (_x25 : ¬ p true 0 4) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x13 : p false 2 4) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h4 : ¬ p true 4 5 := fun t => c21571 h t
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p true 1 3 := fun t => c21520 h t _x13 _x1
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c18989 h t h1 h0 _x15 h7
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c18922 h h2 h1 _x13 t _x5
  have h11 : ¬ p false 3 5 := fun t => c18931 h h1 _x1 t _x13 _x5
  have h12 : ¬ p false 1 6 := fun t => c480 h _x5 h5 _x13 _x15 t h2
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  exact c21410 h h13 h4 h14 _x25 h9 h3 h11
theorem c21584 (_x1 : p false 0 1) (_x13 : p false 2 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : ¬ p true 4 5 := fun t => c21571 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : ¬ p true 3 4 := fun t => c20878 h t
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h10 : ¬ p false 0 2 := fun t => c21577 h t _x13 _x38
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c21520 h t _x13 _x1
  have h13 : ¬ p true 2 6 := fun t => c21582 h t _x1 _x13 _x38
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c18953 h h1 t h0 h14 h2
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c649 h t h11 h3 _x38 h16 h4
  have h18 : ¬ p false 0 5 := fun t => c21583 h t h17 h14 _x1 _x13
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c735 h h8 h19 _x38 h9 t h4
  have h21 : ¬ p true 0 1 := fun t => c21578 h t h16 h20 h17 h12 h11 _x38
  have h22 : p true 1 2 := Classical.byContradiction (fun t => c1311 h h21 t h12 h6 h17 h20 h7 h5)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c1296 h h21 h12 h6 t h17 h20 h7 h5)
  exact c381 h h8 h19 _x38 h9 h22 h23
theorem c21585 (_x13 : p false 2 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h6 : ¬ p false 0 2 := fun t => c21577 h t _x13 _x38
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p false 0 1 := fun t => c21584 h t _x13 _x38
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h10 : ¬ p true 5 6 := fun t => c21423 h h2 h5 h9 t h4 _x38
  have h11 : ¬ p true 3 6 := fun t => c649 h h9 h7 h3 _x38 t h2
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  exact c18891 h h1 h13 h12 _x13 h0
theorem c21586 (_x1 : ¬ p false 0 1) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h7 : ¬ p true 4 5 := fun t => c21571 h t
  have h8 : ¬ p true 3 4 := fun t => c20878 h t
  have h9 : ¬ p true 1 5 := fun t => c19482 h t
  have h10 : ¬ p false 2 4 := fun t => c21585 h t _x38
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c691 h h2 t _x38 h5 h11 h6
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c18952 h h1 h0 h3 t h13
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c735 h h2 t _x38 h4 h11 h6
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h19 : ¬ p true 1 3 := fun t => c155 h h2 h17 t h4 h11 h6
  have h20 : ¬ p true 5 6 := fun t => c21423 h h6 h3 h18 t h4 _x38
  have h21 : ¬ p true 3 6 := fun t => c649 h h18 h15 h5 _x38 t h6
  exact c1699 h h12 h19 h8 h21 h16 h9 h7 h20
theorem c21587 (_x25 : p true 0 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : ¬ p true 4 5 := fun t => c21571 h t
  have h6 : ¬ p true 3 4 := fun t => c20878 h t
  have h7 : ¬ p true 1 5 := fun t => c19482 h t
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c21586 h t _x38)
  have h11 : ¬ p false 2 4 := fun t => c21585 h t _x38
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c691 h h0 t _x38 h9 h12 h4
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c18952 h h2 h1 h8 t h14
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c735 h h0 t _x38 h3 h12 h4
  have h18 : ¬ p true 5 6 := fun t => c21423 h h4 h8 _x25 t h3 _x38
  have h19 : ¬ p true 3 6 := fun t => c649 h _x25 h16 h9 _x38 t h4
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : p true 1 3 := Classical.byContradiction (fun t => c1699 h h13 t h6 h19 h17 h7 h5 h18)
  have h23 : ¬ p false 1 4 := fun t => c520 h h14 h10 t h8 h20 h21
  have h24 : ¬ p true 1 4 := fun t => c103 h _x25 h16 h9 _x38 h22 t
  exact c9 h h23 h24
theorem c21588 (_x18 : p false 3 6) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h7 : ¬ p false 2 5 := fun t => c21342 h t
  have h8 : ¬ p false 2 3 := fun t => c21548 h t
  have h9 : ¬ p false 4 6 := fun t => c21441 h t
  have h10 : ¬ p false 0 6 := fun t => c21125 h t
  have h11 : ¬ p true 0 4 := fun t => c21587 h t _x38
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c21586 h t _x38)
  have h14 : ¬ p false 2 4 := fun t => c21585 h t _x38
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c691 h h2 t _x38 h3 h15 h1
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c18952 h h6 h5 h4 t h17
  have h19 : ¬ p true 0 5 := fun t => c735 h h2 t _x38 h0 h15 h1
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c538 h h20 h13 t _x18 h5 h4
  have h22 : ¬ p false 5 6 := fun t => c534 h h12 h13 h6 t _x18 h5
  exact c1569 h h18 h8 h14 h7 h10 h21 h9 h22
theorem c21589 (_x38 : p true 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : ¬ p false 2 5 := fun t => c21342 h t
  have h5 : ¬ p false 0 6 := fun t => c21125 h t
  have h6 : ¬ p false 4 6 := fun t => c21441 h t
  have h7 : ¬ p false 2 3 := fun t => c21548 h t
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h10 : ¬ p false 2 4 := fun t => c21585 h t _x38
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c691 h h1 t _x38 h0 h11 h2
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c18952 h h3 h8 h9 t h13
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c21586 h t _x38)
  have h16 : ¬ p false 3 6 := fun t => c21588 h t _x38
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c1568 h h14 h7 h10 h4 h5 h16 h6 t)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1571 h h14 h7 h10 h4 h5 t h16 h6)
  exact c548 h h13 h15 h18 h17 h9 h8
theorem c21590 (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c21589 h t
  exact c17 h _x17 h0
theorem c21591 (_x29 : p true 1 3) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : ¬ p true 4 5 := fun t => c21571 h t
  have h5 : ¬ p true 0 5 := fun t => c703 h t _x24 _x39 h3 _x34 h0
  have h6 : ¬ p true 0 1 := fun t => c155 h h1 t _x29 h2 _x34 h3
  have h7 : ¬ p true 1 6 := fun t => c257 h h1 _x25 _x34 h2 _x29 t
  have h8 : ¬ p true 1 4 := fun t => c203 h h1 _x23 h2 _x29 t h3
  have h9 : ¬ p true 1 2 := fun t => c193 h _x25 _x23 t _x29 _x39 h3
  exact c11759 h h8 h9 h5 _x25 h6 h7 _x23 _x24 _x39 h3 h4 _x34
theorem c21592 (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x39 : p true 3 6) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 5 := fun t => c21342 h t
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : ¬ p false 4 6 := fun t => c21441 h t
  have h3 : ¬ p false 2 3 := fun t => c21548 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21590 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h10 : ¬ p true 4 5 := fun t => c21571 h t
  have h11 : ¬ p true 3 5 := fun t => c21589 h t
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1571 h _x2 h3 _x13 h0 h1 t _x18 h2)
  have h15 : ¬ p false 0 3 := fun t => c548 h t _x1 h14 _x21 h7 h6
  have h16 : ¬ p false 0 4 := fun t => c546 h t _x1 h14 _x21 h4 h6
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : ¬ p true 5 6 := fun t => c677 h h18 h17 h8 h5 t h9
  have h20 : ¬ p true 0 5 := fun t => c703 h t h17 _x39 h9 h12 h5
  have h21 : ¬ p true 1 3 := fun t => c21591 h t h18 h17 h13 h12 _x39
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h21)
  have h23 : ¬ p false 2 6 := fun t => c18989 h _x21 h6 h7 t h22
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h25 : ¬ p true 1 4 := fun t => c21319 h h17 h20 _x39 h18 h11 h13 t h21 h24 h9 h12
  have h26 : p true 0 1 := Classical.byContradiction (fun t => c21306 h t h20 h13 h8 h18 h25 h17 _x39 h21 h24 h9 h12)
  have h27 : ¬ p true 1 6 := fun t => c187 h h17 h26 t h9 h12 h8
  have h28 : ¬ p true 1 2 := fun t => c149 h h17 h26 t h12 h9 _x39
  exact c1338 h h28 h21 h25 h27 h20 h11 h10 h19
theorem c21593 (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x39 : p true 3 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21590 h t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : ¬ p false 4 6 := fun t => c21441 h t
  have h7 : ¬ p false 2 3 := fun t => c21548 h t
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c21592 h t _x13 _x21 _x18 _x39 _x1)
  have h10 : ¬ p false 0 3 := fun t => c18952 h h0 h5 h4 h9 t
  have h11 : ¬ p false 0 4 := fun t => c18994 h h0 h5 h9 h3 t
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : ¬ p true 0 5 := fun t => c703 h t h12 _x39 h1 h8 h2
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c18932 h h3 h5 t h9 h14
  have h16 : ¬ p false 1 3 := fun t => c18933 h h14 h5 h9 t h4
  exact c1630 h h10 h16 h7 _x18 h11 h15 _x13 h6
theorem c21594 (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x39 : p true 3 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21590 h t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c21593 h t _x21 _x18 _x39 _x1)
  have h8 : ¬ p false 0 3 := fun t => c19026 h _x1 t h6 h7 h4
  have h9 : ¬ p false 0 5 := fun t => c18931 h h3 _x1 h4 h7 t
  have h10 : ¬ p false 0 2 := fun t => c64 h t _x1 h5 h4 h3 h7
  have h11 : ¬ p false 1 6 := fun t => c18979 h _x21 h3 t h7 h4
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h16 : ¬ p true 0 4 := fun t => c729 h h13 t h2 _x39 h0 h1
  have h17 : ¬ p true 0 1 := fun t => c303 h h13 t h15 _x39 h0 h1
  exact c21398 h h13 h14 h16 h17 h12 h0 _x39
theorem c21595 (_x13 : p false 2 4) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c21590 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h7 : ¬ p true 3 4 := fun t => c20878 h t
  have h8 : ¬ p true 4 5 := fun t => c21571 h t
  have h9 : ¬ p true 1 5 := fun t => c19482 h t
  have h10 : ¬ p false 0 3 := fun t => c19026 h _x1 t h0 _x13 h1
  have h11 : ¬ p false 0 5 := fun t => c18931 h h3 _x1 h1 _x13 t
  have h12 : ¬ p false 0 2 := fun t => c64 h t _x1 h2 h1 h3 _x13
  have h13 : ¬ p true 1 3 := fun t => c21520 h t _x13 _x1
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h17 : ¬ p true 0 4 := fun t => c677 h t h14 h6 h5 _x42 h4
  have h18 : ¬ p true 2 4 := fun t => c673 h h15 h14 h6 t h4 _x42
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c21398 h h15 h16 h17 t h14 h6 _x39)
  have h20 : ¬ p true 1 6 := fun t => c303 h h15 h19 t _x39 h6 h5
  have h21 : ¬ p true 1 2 := fun t => c265 h h15 h19 t h6 _x39 _x42
  exact c1291 h h21 h13 h9 h20 h17 h18 h7 h8
theorem c21596 (_x18 : ¬ p false 3 6) (_x39 : p true 3 6) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21590 h t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h7 : ¬ p false 0 6 := fun t => c21125 h t
  have h8 : ¬ p false 2 3 := fun t => c21548 h t
  have h9 : ¬ p false 4 6 := fun t => c21441 h t
  have h10 : ¬ p false 2 5 := fun t => c21342 h t
  have h11 : ¬ p false 5 6 := fun t => c21594 h t _x18 _x1 _x39
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c21595 h t h12 _x39 _x1
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c1568 h t h8 h13 h10 h7 _x18 h9 h11)
  have h15 : ¬ p false 0 3 := fun t => c18952 h h3 h5 h6 h14 t
  have h16 : ¬ p false 0 4 := fun t => c18994 h h3 h5 h14 h4 t
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  exact c677 h h18 h17 h0 h1 h12 h2
theorem c21597 (_x2 : p false 0 2) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p false 2 3 := fun t => c21548 h t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c21590 h t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p false 0 3 := fun t => c18952 h h0 h6 h5 _x2 t
  have h10 : ¬ p false 0 4 := fun t => c18994 h h0 h6 _x2 h4 t
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c912 h h9 h10 t h2 h3 _x13 h1 _x15)
  have h12 : ¬ p false 1 4 := fun t => c18932 h h4 h6 t _x2 h11
  have h13 : ¬ p false 1 3 := fun t => c18933 h h11 h6 _x2 t h5
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h13 t)
  exact c18613 h h9 h14 h8 h15 h7
theorem c21598 (_x24 : p true 0 3) (_x13 : ¬ p false 2 4) (_x39 : p true 3 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h4 : ¬ p false 2 5 := fun t => c21342 h t
  have h5 : ¬ p false 2 3 := fun t => c21548 h t
  have h6 : ¬ p false 4 6 := fun t => c21441 h t
  have h7 : ¬ p false 0 6 := fun t => c21125 h t
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c21596 h t _x39 _x1)
  have h12 : ¬ p false 2 6 := fun t => c18953 h h0 h11 h10 t h3
  have h13 : ¬ p false 0 2 := fun t => c21597 h t _x13 h12
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h15 : ¬ p true 0 5 := fun t => c703 h t _x24 _x39 h1 h14 h2
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c538 h h16 _x1 t h11 h10 h3
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c1569 h h13 h5 _x13 h4 h7 h17 h6 t)
  have h20 : ¬ p true 1 4 := fun t => c239 h h9 _x24 h8 h14 t h18
  have h21 : ¬ p false 1 4 := fun t => c516 h h16 _x1 t h10 h11 h19
  exact c9 h h21 h20
theorem c21599 (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x39 : p true 3 6) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 5 := fun t => c21342 h t
  have h1 : ¬ p false 2 3 := fun t => c21548 h t
  have h2 : ¬ p false 4 6 := fun t => c21441 h t
  have h3 : ¬ p false 0 6 := fun t => c21125 h t
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h8 : ¬ p true 0 3 := fun t => c21598 h t _x13 _x39 _x1
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c21596 h t _x39 _x1)
  have h11 : ¬ p false 2 6 := fun t => c18953 h h6 h10 h5 t h4
  have h12 : ¬ p false 0 2 := fun t => c21597 h t _x13 h11
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c1569 h h12 h1 _x13 h0 h3 _x11 h2 t)
  have h16 : ¬ p false 1 4 := fun t => c520 h h9 _x1 t h4 h15 h10
  have h17 : ¬ p false 0 4 := fun t => c534 h t _x1 h6 h15 h10 h5
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  exact c209 h h19 h13 h7 _x39 h14 h18
theorem c21600 (_x13 : ¬ p false 2 4) (_x39 : p true 3 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c21596 h t _x39 _x1)
  have h7 : ¬ p true 0 3 := fun t => c21598 h t _x13 _x39 _x1
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c21599 h t _x13 _x39 _x1)
  have h10 : ¬ p false 0 4 := fun t => c580 h t h8 h6 h9 h0 h1
  have h11 : ¬ p false 0 5 := fun t => c538 h t _x1 h9 h6 h2 h1
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  exact c729 h h13 h12 h4 _x39 h3 h5
theorem c21601 (_x39 : p true 3 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c21596 h t _x39 _x1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c21600 h t _x39 _x1)
  have h4 : ¬ p true 5 6 := fun t => c21595 h h3 t _x39 _x1
  have h5 : ¬ p false 5 6 := fun t => c18891 h h1 h2 t h3 h0
  exact c21 h h5 h4
theorem c21602 (_x13 : p false 2 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21590 h t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h7 : ¬ p true 4 5 := fun t => c21571 h t
  have h8 : ¬ p true 3 4 := fun t => c20878 h t
  have h9 : ¬ p true 1 5 := fun t => c19482 h t
  have h10 : ¬ p true 3 6 := fun t => c21601 h t _x1
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c19026 h _x1 t h2 _x13 h3
  have h13 : ¬ p false 0 5 := fun t => c18931 h h1 _x1 h3 _x13 t
  have h14 : ¬ p true 1 3 := fun t => c21520 h t _x13 _x1
  have h15 : ¬ p false 5 6 := fun t => c18891 h h0 h11 t _x13 h1
  have h16 : ¬ p false 1 6 := fun t => c18955 h h11 _x13 h2 t h3
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h21 : ¬ p true 1 2 := fun t => c357 h h18 h17 h6 t h20 h19
  have h22 : ¬ p true 0 4 := fun t => c677 h t h17 h6 h5 h19 h4
  have h23 : ¬ p true 2 4 := fun t => c673 h h18 h17 h6 t h4 h19
  have h24 : ¬ p true 0 1 := fun t => c307 h h17 t h20 h19 h5 h6
  exact c1311 h h24 h21 h14 h9 h22 h23 h8 h7
theorem c21603 (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c21590 h t)
  have h1 : ¬ p true 3 4 := fun t => c20878 h t
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : ¬ p false 0 6 := fun t => c21125 h t
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h6 : ¬ p false 4 6 := fun t => c21441 h t
  have h7 : ¬ p false 2 3 := fun t => c21548 h t
  have h8 : ¬ p false 2 5 := fun t => c21342 h t
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h12 : ¬ p true 3 6 := fun t => c21601 h t _x1
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c21602 h t _x1
  have h15 : ¬ p false 2 6 := fun t => c18953 h h5 h13 h9 t h10
  have h16 : ¬ p false 0 2 := fun t => c21597 h t h14 h15
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c1569 h h16 h7 h14 h8 h4 t h6 _x21)
  have h18 : ¬ p false 0 5 := fun t => c538 h t _x1 h17 h13 h9 h10
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h22 : ¬ p true 0 3 := fun t => c673 h h19 t h2 h21 h3 h20
  have h23 : ¬ p false 0 4 := fun t => c540 h t _x1 h17 h13 h0 h10
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h23 t)
  have h25 : ¬ p true 1 2 := fun t => c14254 h h8 h22 h6 h19 h24 h20 h15 h1 t
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h27 : ¬ p true 1 4 := fun t => c457 h h24 h26 h11 h20 _x32 t
  have h28 : ¬ p true 0 1 := fun t => c427 h h24 t _x32 h20 h11 h21
  exact c21495 h h25 h27 h24 h28 h19 h20 h21
theorem c21604 (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 3 := fun t => c21548 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c21590 h t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h7 : ¬ p false 2 5 := fun t => c21342 h t
  have h8 : ¬ p false 4 6 := fun t => c21441 h t
  have h9 : ¬ p true 3 4 := fun t => c20878 h t
  have h10 : ¬ p true 1 5 := fun t => c19482 h t
  have h11 : ¬ p true 3 5 := fun t => c21589 h t
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h14 : ¬ p true 3 6 := fun t => c21601 h t _x1
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c18953 h h0 h15 h3 t h4
  have h17 : ¬ p false 2 4 := fun t => c21602 h t _x1
  have h18 : ¬ p false 0 2 := fun t => c21597 h t h17 h16
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1569 h h18 h1 h17 h7 h2 t h8 _x21)
  have h23 : ¬ p false 0 5 := fun t => c538 h t _x1 h22 h15 h3 h4
  have h24 : ¬ p false 0 4 := fun t => c540 h t _x1 h22 h15 h5 h4
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h24 t)
  have h27 : ¬ p true 0 3 := fun t => c673 h h25 t h6 h20 h12 h21
  have h28 : ¬ p true 1 2 := fun t => c14254 h h7 h27 h8 h25 h26 h21 h16 h9 t
  have h29 : ¬ p true 1 6 := fun t => c21603 h t _x21 _x1
  have h30 : p true 0 1 := Classical.byContradiction (fun t => c1248 h t h28 h10 h29 h27 h9 h11 h14)
  exact c21090 h h21 h30 h29 h13 h26 h27 h19 h14 h12
theorem c21605 (_x42 : p true 5 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h6 : ¬ p true 3 6 := fun t => c21601 h t _x1
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21604 h t _x1)
  have h9 : ¬ p false 0 4 := fun t => c534 h t _x1 h0 h8 h7 h3
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p false 2 6 := fun t => c18953 h h0 h7 h3 t h4
  have h12 : ¬ p false 2 4 := fun t => c21602 h t _x1
  have h13 : ¬ p false 0 2 := fun t => c21597 h t h12 h11
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c677 h h10 t h2 h5 _x42 h1
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c520 h h16 _x1 t h4 h8 h7
  have h18 : ¬ p false 1 6 := fun t => c548 h h16 _x1 t h8 h4 h3
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  exact c457 h h10 h14 h5 _x42 h20 h19
theorem c21606 (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h4 : ¬ p true 4 5 := fun t => c21571 h t
  have h5 : ¬ p true 3 4 := fun t => c20878 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h10 : ¬ p true 3 6 := fun t => c21601 h t _x1
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c18953 h h2 h11 h3 t h7
  have h13 : ¬ p false 2 4 := fun t => c21602 h t _x1
  have h14 : ¬ p false 0 2 := fun t => c21597 h t h13 h12
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21604 h t _x1)
  have h17 : ¬ p false 0 4 := fun t => c534 h t _x1 h2 h16 h11 h3
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 1 3 := fun t => c205 h h18 h15 h0 t _x32 h1
  have h20 : ¬ p true 5 6 := fun t => c21605 h t _x1
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c1699 h _x24 h19 h5 h10 t h6 h4 h20)
  have h24 : ¬ p false 1 4 := fun t => c520 h h22 _x1 t h7 h16 h11
  have h25 : ¬ p true 1 4 := fun t => c497 h h9 h23 h8 h21 t _x32
  exact c9 h h24 h25
theorem c21607 (_x9 : p false 1 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h3 : ¬ p false 2 5 := fun t => c21342 h t
  have h4 : ¬ p false 0 6 := fun t => c21125 h t
  have h5 : ¬ p false 2 3 := fun t => c21548 h t
  have h6 : ¬ p true 3 6 := fun t => c21601 h t _x1
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21604 h t _x1)
  have h9 : ¬ p false 0 4 := fun t => c534 h t _x1 h0 h8 h7 h2
  have h10 : ¬ p false 2 4 := fun t => c21602 h t _x1
  have h11 : ¬ p false 2 6 := fun t => c18953 h h0 h7 h2 t h1
  have h12 : ¬ p false 0 3 := fun t => c520 h t _x1 _x9 h1 h8 h7
  have h13 : ¬ p false 0 5 := fun t => c516 h t _x1 _x9 h2 h7 h8
  exact c912 h h12 h9 h13 h4 h5 h10 h3 h11
theorem c21608 (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c21342 h t
  have h2 : ¬ p false 0 6 := fun t => c21125 h t
  have h3 : ¬ p false 2 3 := fun t => c21548 h t
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h8 : ¬ p false 1 4 := fun t => c21607 h t _x1
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c21601 h t _x1
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21604 h t _x1)
  have h13 : ¬ p false 0 4 := fun t => c534 h t _x1 h0 h12 h11 h7
  have h14 : ¬ p false 2 4 := fun t => c21602 h t _x1
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p false 2 6 := fun t => c18953 h h0 h11 h7 t h6
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c912 h _x3 h13 t h2 h3 h14 h1 h16)
  have h19 : ¬ p true 1 6 := fun t => c239 h h5 h17 h4 h15 h9 t
  have h20 : ¬ p false 1 6 := fun t => c538 h h18 _x1 t h11 h7 h6
  exact c11 h h20 h19
theorem c21609 (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h4 : ¬ p true 3 6 := fun t => c21601 h t _x1
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c18953 h h0 h5 h1 t h2
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21604 h t _x1)
  have h9 : ¬ p false 0 4 := fun t => c534 h t _x1 h0 h8 h5 h1
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p false 1 4 := fun t => c21607 h t _x1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c21608 h t _x1)
  have h14 : ¬ p false 1 6 := fun t => c548 h h13 _x1 t h8 h2 h1
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c21606 h t h15 _x1)
  exact c241 h h10 h16 h3 h7 h15 h12
theorem c21610 (_x22 : ¬ p true 0 1) : False := by
  have h0 : ¬ p false 0 1 := fun t => c21609 h t
  exact c1 h h0 _x22
theorem c21611 (_x25 : ¬ p true 0 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c21609 h t
  exact c16879 h _x25 h0
theorem c21612 (_x15 : ¬ p false 2 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c21125 h t
  have h1 : ¬ p false 0 1 := fun t => c21609 h t
  have h2 : ¬ p false 2 5 := fun t => c21342 h t
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c21611 h t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c21610 h t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : ¬ p false 1 3 := fun t => c17286 h h2 _x15 h0 t h1
  have h9 : ¬ p true 1 3 := fun t => c157 h h3 h4 t h6 h7 h5
  exact c8 h h8 h9
theorem c21613 (_x18 : p false 3 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c21612 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c21572 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  exact c18953 h h2 _x18 h3 h0 h1
theorem c21614 (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c21613 h t
  exact c18 h h0 _x39
theorem c21615 (_x28 : p true 1 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c21614 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c21610 h t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c21611 h t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  exact c145 h h3 h1 _x28 h4 h0 h2
theorem c21616 (_x26 : p true 0 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c21614 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c21611 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  exact c729 h _x26 h1 h3 h0 h4 h2
theorem c21617 (_x5 : ¬ p false 0 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c21616 h t
  exact c5 h _x5 h0
theorem c21618 (_x30 : p true 1 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c21126 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c21614 h t)
  have h2 : ¬ p true 4 5 := fun t => c21571 h t
  have h3 : ¬ p true 1 2 := fun t => c21615 h t
  have h4 : ¬ p true 3 5 := fun t => c21589 h t
  have h5 : ¬ p true 0 5 := fun t => c21616 h t
  have h6 : ¬ p true 1 5 := fun t => c19482 h t
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c21617 h t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c21610 h t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h13 : ¬ p true 2 4 := fun t => c167 h h0 h10 _x30 t h11 h1
  have h14 : ¬ p true 0 2 := fun t => c177 h t h10 _x30 h12 h1 h11
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c1551 h h14 h3 h13 t h5 h6 h4 h2)
  have h17 : ¬ p false 0 3 := fun t => c18922 h h8 h7 h15 t h9
  have h18 : ¬ p true 0 3 := fun t => c175 h t h10 _x30 h12 h16 h11
  exact c3 h h17 h18
theorem c21619 (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p true 1 4 := fun t => c21618 h t
  exact c9 h _x9 h0
theorem c21620 (_x2 : p false 0 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c21619 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c21617 h t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21590 h t)
  exact c18932 h h3 h1 h0 _x2 h2
theorem c21621 (_x21 : p false 5 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c21619 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c21612 h t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c21590 h t)
  exact c18981 h _x21 h1 h3 h2 h0
theorem c21623 (_x42 : ¬ p true 5 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c21621 h t
  exact c21 h h0 _x42
theorem c21624 (_x13 : ¬ p false 2 4) : False := by
  have h0 : ¬ p false 5 6 := fun t => c21621 h t
  have h1 : ¬ p false 0 6 := fun t => c21125 h t
  have h2 : ¬ p false 2 3 := fun t => c21548 h t
  have h3 : ¬ p false 3 6 := fun t => c21613 h t
  have h4 : ¬ p false 4 6 := fun t => c21441 h t
  have h5 : ¬ p false 0 2 := fun t => c21620 h t
  have h6 : ¬ p false 2 5 := fun t => c21342 h t
  exact c1568 h h5 h2 _x13 h6 h1 h3 h4 h0
theorem c21625 (_x24 : p true 0 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21623 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c21549 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c21343 h t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c21442 h t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c21611 h t)
  exact c677 h h4 _x24 h1 h2 h0 h3
theorem c21628 (_x3 : p false 0 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c21624 h t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c21617 h t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20879 h t)
  exact c18922 h h2 h3 h0 _x3 h1
theorem impossible  : False := by
  have h0 : ¬ p false 0 3 := fun t => c21628 h t
  have h1 : ¬ p true 0 3 := fun t => c21625 h t
  exact c3 h h0 h1
#print axioms impossible
end A5.SevenCert
