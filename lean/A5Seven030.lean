import A5Seven029
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c6616 (_x4 : p false 0 4) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h3 : ¬ p false 1 3 := fun t => c82 h _x5 h1 h2 t _x9 _x19
  have h4 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p false 0 3 := fun t => c4881 h _x4 t h5 h1
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p false 5 6 := fun t => c6612 h t _x4 _x9 _x19 _x5 _x17 _x6 _x29
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c6614 h t _x4 _x9 _x19 _x5 _x17 _x6 _x29)
  have h12 : ¬ p false 1 6 := fun t => c458 h _x5 h1 h11 t _x9 _x19
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c6615 h t h12 h11 h10 h8 h3 _x9 _x19 _x5 h5 _x17 _x6)
  have h15 : ¬ p false 2 5 := fun t => c50 h _x5 h5 _x9 h14 h2 t
  have h16 : ¬ p false 1 2 := fun t => c22 h _x5 h5 t h2 h14 _x19
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h16 t)
  exact c365 h h7 h9 h6 h17 h18 h13
theorem c6617 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x9 : p false 1 4) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 1 6 := fun t => c458 h _x5 h1 _x15 t _x9 h0
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c587 h _x27 _x25 t _x29 _x38 _x42
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : ¬ p false 1 5 := fun t => c86 h _x5 h1 _x12 _x16 _x9 t
  have h7 : ¬ p false 2 5 := fun t => c50 h _x5 h5 _x9 _x16 _x12 t
  have h8 : ¬ p false 1 2 := fun t => c22 h _x5 h5 t _x12 _x16 h0
  have h9 : ¬ p false 3 6 := fun t => c658 h _x5 h1 _x15 t _x16 h0
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h14 : ¬ p true 3 4 := fun t => c599 h _x27 _x25 t _x38 h10 h3
  have h15 : ¬ p true 2 4 := fun t => c475 h _x27 _x25 t h12 h10 _x42
  have h16 : ¬ p true 0 3 := fun t => c347 h _x27 t _x29 h12 h11 _x42
  have h17 : ¬ p true 0 5 := fun t => c375 h _x27 t h11 h12 _x29 h13
  exact c1061 h _x22 _x23 h16 h17 h4 h15 h14 _x40
theorem c6618 (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 0 4 := fun t => c6616 h t _x9 h1 _x5 _x17 _x6 _x29
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h7 : ¬ p false 1 3 := fun t => c82 h _x5 h5 h6 t _x9 h1
  have h8 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p false 1 6 := fun t => c458 h _x5 h5 _x15 t _x9 h1
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p false 3 4 := fun t => c6617 h t _x15 h0 h3 _x9 _x40 _x5 h8 h6 h4 h10 h11 _x29
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c6615 h h14 h12 _x15 _x21 t h7 _x9 h1 _x5 h9 _x17 _x6)
  have h17 : ¬ p false 4 6 := fun t => c174 h h16 h9 _x9 t _x15 h6
  have h18 : ¬ p false 2 5 := fun t => c54 h h16 h9 _x9 h1 t h6
  have h19 : ¬ p false 1 2 := fun t => c114 h _x5 h16 h6 t _x9 h1
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h22 : p true 1 2 := Classical.byContradiction (fun t => c7 h h19 t)
  exact c767 h h13 h22 h21 h10 h15 h20
theorem c6619 (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 0 4 := fun t => c6616 h t _x9 _x19 _x5 _x17 _x6 _x29
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h6 : ¬ p false 1 3 := fun t => c82 h _x5 h4 h5 t _x9 _x19
  have h7 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h12 : ¬ p true 2 5 := fun t => c719 h h10 h2 h11 h9 t h0
  have h13 : ¬ p true 1 2 := fun t => c259 h h10 h2 h11 _x29 t h0
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h16 : ¬ p false 0 3 := fun t => c54 h t h8 _x9 _x19 h14 h5
  exact c6608 h _x21 h15 _x15 _x16 h6 _x19 _x5 h16 h4 _x17 _x6
theorem c6620 (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 0 4 := fun t => c6616 h t _x9 h0 _x5 _x17 _x6 _x29
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : ¬ p true 1 4 := fun t => c587 h h9 h2 t _x29 h8 h10
  have h12 : ¬ p false 2 6 := fun t => c6618 h t _x21 _x9 _x40 _x5 _x17 _x6 _x29
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c6619 h t h12 _x21 _x9 h0 _x5 _x17 _x6 _x29)
  have h15 : ¬ p false 1 5 := fun t => c86 h _x5 h7 h5 h14 _x9 t
  have h16 : ¬ p false 2 5 := fun t => c50 h _x5 h4 _x9 h14 h5 t
  have h17 : ¬ p false 1 2 := fun t => c22 h _x5 h4 t h5 h14 h0
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h h17 t)
  have h21 : ¬ p true 3 4 := fun t => c595 h h9 h2 t _x29 h18 h10
  have h22 : ¬ p true 2 4 := fun t => c475 h h9 h2 t h20 h18 h10
  have h23 : ¬ p true 0 3 := fun t => c351 h h9 t _x29 h18 h19 h13
  have h24 : ¬ p true 0 5 := fun t => c379 h h9 t h8 _x29 h20 h13
  exact c1061 h h3 h6 h23 h24 h11 h22 h21 _x40
theorem c6621 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x25 : p true 0 4) (_x9 : p false 1 4) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 4 6 := fun t => c624 h _x5 _x2 _x12 _x16 t _x21
  have h2 : ¬ p false 2 5 := fun t => c50 h _x5 _x1 _x9 _x16 _x12 t
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h4 : ¬ p false 0 3 := fun t => c4960 h _x38 h1 h2 _x15 t _x2 _x1
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h6 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 h5 h0 h3
  exact c3 h h4 h6
theorem c6622 (_x9 : p false 1 4) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p false 1 3 := fun t => c82 h _x5 h5 h3 t _x9 h0
  have h9 : ¬ p false 0 4 := fun t => c6616 h t _x9 h0 _x5 _x17 _x6 _x29
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c6620 h t _x9 _x40 _x5 _x17 _x6 _x29)
  have h12 : ¬ p false 2 6 := fun t => c400 h h5 h2 _x9 h0 h11 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p false 3 4 := fun t => c6621 h t h12 h11 h10 _x9 _x5 h2 h3 h5 h6
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c719 h h7 h10 h15 h6 t h13
  have h17 : ¬ p true 1 2 := fun t => c259 h h7 h10 h15 _x29 t h13
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h17)
  have h20 : ¬ p false 4 6 := fun t => c404 h h5 h2 _x9 t h11 h18
  have h21 : ¬ p false 0 3 := fun t => c54 h t h2 _x9 h0 h18 h3
  have h22 : ¬ p false 3 6 := fun t => c264 h _x5 h2 h19 h3 t h11
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c1726 h h21 h8 h14 _x17 _x6 t h12 h20)
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h26 : ¬ p false 2 4 := fun t => c444 h _x5 h5 t _x9 h24 h11
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c13 h h26 t)
  have h28 : ¬ p true 1 4 := fun t => c231 h h7 h23 _x29 t h27 h13
  have h29 : ¬ p true 5 6 := fun t => c697 h h10 h23 h6 t h13 h27
  have h30 : p true 1 6 := Classical.byContradiction (fun t => c5803 h h13 h25 _x40 h29 h27 h28 t h10 h15 h7 _x29 h6)
  exact c233 h h10 h23 _x29 h30 h13 h27
theorem c6623 (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 1 4 := fun t => c6622 h t _x40 _x5 _x17 _x6 _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p true 1 2 := fun t => c259 h h3 _x25 h7 _x29 t h8
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c264 h _x5 h5 h10 h6 t _x21
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c591 h h3 _x25 h2 t h0 h12
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p true 2 3 := fun t => c253 h h3 _x25 h2 _x29 t h8
  have h16 : ¬ p true 5 6 := fun t => c587 h h3 _x25 h2 _x29 h0 t
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h18 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h21 : ¬ p false 0 3 := fun t => c6454 h _x25 _x34 h16 h7 h8 _x40 h11 h17 h2 h15 t _x17 _x6 _x29
  have h22 : ¬ p false 4 6 := fun t => c416 h h19 h5 h14 _x21 t h20
  have h23 : ¬ p false 1 6 := fun t => c428 h h19 h5 t _x21 h17 h20
  have h24 : ¬ p false 1 3 := fun t => c34 h _x5 h5 t h6 h20 h17
  exact c1726 h h21 h24 _x16 _x17 _x6 h23 _x15 h22
theorem c6624 (_x25 : p true 0 4) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 1 4 := fun t => c6622 h t _x40 _x5 _x17 _x6 _x29
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h8 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p true 1 2 := fun t => c259 h h11 _x25 h0 _x29 t h1
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c264 h _x5 h6 h13 h7 t _x21
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c591 h h11 _x25 h3 t h10 h15
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c6623 h t _x25 _x16 _x15 _x21 _x40 _x5 _x17 _x6 _x29)
  have h19 : ¬ p true 0 3 := fun t => c231 h h11 t _x29 h3 h18 h1
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c306 h h20 h6 t _x21 _x14 h7
  have h22 : ¬ p false 0 4 := fun t => c4881 h t h20 h6 h9
  have h23 : ¬ p false 2 4 := fun t => c66 h h20 h6 h17 h4 t h7
  exact c1836 h h22 h2 h23 _x16 _x6 h21 _x15 h14
theorem c6625 (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 1 4 := fun t => c6622 h t _x40 _x5 _x17 _x6 _x29
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h8 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p true 0 4 := fun t => c6624 h t _x14 _x16 _x15 _x21 _x40 _x5 _x17 _x6 _x29
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c4881 h h12 t h6 h9
  have h14 : ¬ p false 1 3 := fun t => c36 h h12 h6 t h7 _x14 h4
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 2 4 := fun t => c231 h h10 h15 _x29 h3 t h1
  have h17 : ¬ p true 1 2 := fun t => c243 h h10 h15 h0 h3 t h1
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h17)
  have h20 : ¬ p false 1 6 := fun t => c428 h h9 h6 t _x21 h4 h18
  have h21 : ¬ p false 4 6 := fun t => c384 h _x5 h6 h19 h18 t _x21
  exact c1726 h h13 h14 _x16 _x17 _x6 h20 _x15 h21
theorem c6626 (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 1 4 := fun t => c6622 h t _x40 _x5 _x17 _x6 _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h10 : ¬ p false 2 5 := fun t => c6625 h t _x16 _x15 _x21 _x40 _x5 _x17 _x6 _x29
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c719 h h8 t h9 h7 h11 h0
  have h13 : ¬ p true 4 6 := fun t => c813 h h2 _x29 h7 h11 h0 t
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : ¬ p false 0 3 := fun t => c4881 h h14 t h4 h6
  have h17 : ¬ p true 0 3 := fun t => c6301 h h0 _x21 h15 h4 t h2 h11 h6 h8 _x29
  exact c3 h h16 h17
theorem c6627 (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c6622 h t _x40 _x5 _x17 _x6 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c6626 h t _x15 _x21 _x40 _x5 _x17 _x6 _x29)
  have h12 : ¬ p false 4 6 := fun t => c624 h _x5 h7 h5 h11 t _x21
  have h13 : ¬ p false 1 2 := fun t => c22 h _x5 h4 t h5 h11 h2
  have h14 : ¬ p false 1 5 := fun t => c68 h h7 h4 t h2 h11 h5
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h13 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h18 : ¬ p true 0 5 := fun t => c615 h h9 t h8 _x29 h1 h15
  have h19 : ¬ p true 0 3 := fun t => c571 h h9 t h8 h17 h1 h15
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c4881 h t h20 h4 h7
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : ¬ p true 5 6 := fun t => c587 h h9 h22 h1 _x29 h8 t
  have h24 : ¬ p true 3 6 := fun t => c591 h h9 h22 h1 h17 h8 t
  exact c5077 h h15 h24 h10 h19 h18 h23 _x40 h17 h1 h16 _x29 h8
theorem c6628 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x30 : p true 1 4) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c668 h t _x2 _x15 _x21 _x19 _x16
  have h1 : ¬ p false 4 6 := fun t => c624 h _x5 _x2 _x12 _x16 t _x21
  have h2 : ¬ p false 1 5 := fun t => c68 h _x2 _x1 t _x19 _x16 _x12
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  exact c571 h _x27 h3 _x38 h5 _x30 h4
theorem c6629 (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x31 : ¬ p true 1 5) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c231 h _x27 _x24 _x29 _x30 t _x36
  have h1 : ¬ p true 1 2 := fun t => c243 h _x27 _x24 _x37 _x30 t _x36
  have h2 : ¬ p true 2 3 := fun t => c253 h _x27 _x25 _x30 _x29 t _x36
  exact c1559 h _x23 h1 h2 h0 _x26 _x31 _x40 _x42
theorem c6630 (_x28 : ¬ p true 1 2) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x18 : ¬ p false 3 6) (_x26 : ¬ p true 0 5) (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x24 : p true 0 3) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 1 5 := fun t => c571 h _x27 _x24 h0 t h1 h2
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c1554 h _x23 _x28 t _x36 _x26 h3 _x40 _x42)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c1549 h _x23 _x28 t _x36 _x26 h3 _x40 _x42)
  have h9 : ¬ p false 0 4 := fun t => c392 h t _x1 h6 _x15 _x21 h4
  have h10 : ¬ p true 1 6 := fun t => c239 h _x27 _x24 h7 h8 h1 t
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c1625 h _x3 _x8 _x17 _x18 h9 _x9 t _x20)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  exact c428 h h5 _x1 h12 _x21 h4 h11
theorem c6631 (_x25 : p true 0 4) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 1 5 := fun t => c571 h _x27 _x24 h1 t h2 h3
  have h5 : ¬ p true 0 5 := fun t => c615 h _x27 t h1 _x29 h2 h3
  have h6 : ¬ p true 5 6 := fun t => c587 h _x27 _x25 h2 _x29 h1 t
  have h7 : ¬ p true 2 6 := fun t => c6629 h t h6 _x25 h4 h5 _x24 _x37 h2 _x40 _x23 _x27 _x29
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c6630 h t h7 h6 _x18 h5 _x20 _x3 _x24 _x8 _x15 _x21 _x9 _x40 _x1 _x23 _x17 _x27)
  have h9 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 _x29 h8 t h3
  exact c6594 h _x25 h5 h9 h7 h8 h6 h2 h0 _x40 _x23 h1 _x27
theorem c6632 (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 1 5 := fun t => c571 h _x27 _x24 h3 t h0 h4
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c296 h h2 _x1 h6 _x21 t _x12
  have h8 : ¬ p true 0 4 := fun t => c6631 h t h7 _x20 _x3 _x24 _x37 _x8 _x15 _x21 _x9 _x40 _x1 _x23 _x17 _x27 _x29
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 1 2 := fun t => c392 h h9 _x1 t _x15 _x21 h1
  have h11 : ¬ p false 2 4 := fun t => c414 h h9 _x1 h6 _x21 _x15 t
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  exact c227 h _x27 _x24 _x29 h12 h13 h4
theorem c6633 (_x3 : ¬ p false 0 3) (_x24 : p true 0 3) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p false 3 4 := fun t => c6628 h t _x15 _x21 h4 h3 _x5 h2 _x12 h1 h0 _x27
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p false 1 3 := fun t => c276 h _x5 h2 t _x12 _x15 _x21
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c6632 h t _x3 _x24 h6 h7 _x15 _x21 _x9 _x40 h2 _x12 _x23 _x17 _x27 _x29)
  have h9 : ¬ p false 3 6 := fun t => c630 h _x5 h1 _x12 t h8 h3
  have h10 : ¬ p false 1 5 := fun t => c412 h h1 h2 t h3 h8 _x15
  have h11 : ¬ p false 1 2 := fun t => c390 h _x5 h2 t _x15 h8 h3
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c1213 h h11 _x9 h10 t _x3 h5 _x17 h9)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h16 : ¬ p false 2 4 := fun t => c418 h _x5 h2 h13 _x15 t h3
  have h17 : ¬ p false 2 5 := fun t => c424 h h1 h2 h13 h8 h3 t
  have h18 : ¬ p true 5 6 := fun t => c563 h _x27 _x24 h6 h4 h14 t
  have h19 : ¬ p true 4 6 := fun t => c571 h _x27 _x24 h0 h14 h4 t
  have h20 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 h6 h4 h15 t
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c3155 h _x24 _x22 h18 h0 h4 t h21 h14 h20 h19 h22 _x29)
  exact c853 h h23 h14 h22 h21 h6 h12
theorem c6634 (_x24 : p true 0 3) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c6633 h t _x24 _x15 _x21 _x9 _x40 _x5 _x22 _x12 _x23 _x17 _x27 _x29)
  have h5 : ¬ p false 1 5 := fun t => c294 h h4 h2 t _x21 _x15 _x12
  have h6 : ¬ p false 4 6 := fun t => c678 h _x5 h4 _x12 _x15 t h1
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  exact c571 h _x27 _x24 h3 h7 h0 h8
theorem c6635 (_x21 : p false 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c6622 h t _x40 _x5 _x17 _x6 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c6627 h t _x21 _x40 _x5 _x17 _x6 _x29)
  have h11 : ¬ p false 3 4 := fun t => c6628 h t h10 _x21 h1 h2 _x5 h4 h5 h7 h8 h9
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c6634 h t h10 _x21 h0 _x40 _x5 h3 h5 h6 _x17 h9 _x29
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c294 h h14 h4 t _x21 h10 h5
  have h16 : ¬ p false 0 4 := fun t => c4881 h t h14 h4 h7
  have h17 : ¬ p false 4 6 := fun t => c678 h _x5 h14 h5 h10 t h2
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h21 : ¬ p true 5 6 := fun t => c595 h h9 h19 h12 _x29 h18 t
  have h22 : ¬ p true 1 6 := fun t => c599 h h9 h19 h12 h8 h18 t
  have h23 : ¬ p true 0 5 := fun t => c611 h h9 t h18 _x29 h12 h20
  have h24 : ¬ p true 3 6 := fun t => c591 h h9 h19 h1 h18 h8 t
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c1155 h h3 h6 h13 h23 h22 t h24 h21)
  have h27 : ¬ p false 2 5 := fun t => c306 h h14 h4 h25 _x21 t h5
  have h28 : ¬ p true 2 5 := fun t => c813 h h1 _x29 h8 t h26 h20
  exact c14 h h27 h28
theorem c6636 (_x15 : p false 2 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : ¬ p false 4 6 := fun t => c412 h _x2 _x1 _x10 _x19 t _x15
  have h2 : ¬ p false 1 6 := fun t => c460 h _x4 _x2 _x15 t _x10 _x19
  exact c1724 h h0 _x8 _x16 _x17 _x6 h2 h1 _x21
theorem c6637 (_x10 : p false 1 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x30 : p true 1 4) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 3 4 := fun t => c68 h _x2 _x1 _x10 _x19 t _x12
  have h4 : ¬ p false 1 3 := fun t => c84 h _x4 _x2 _x12 t _x10 _x19
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h6 : ¬ p false 2 6 := fun t => c6636 h t h4 h3 _x10 _x4 _x21 _x19 _x1 _x2 _x17 _x6
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p false 1 2 := fun t => c6613 h t h6 _x21 h0 h4 _x19 _x5 _x1 _x12 _x2 _x17 _x6
  have h9 : ¬ p true 1 2 := fun t => c243 h h2 h1 h5 _x30 t h7
  exact c7 h h8 h9
theorem c6638 (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p false 1 4 := fun t => c6622 h t _x40 _x5 _x17 _x6 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 5 6 := fun t => c6635 h t _x40 _x5 _x17 _x6 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c587 h h6 t h9 _x29 h5 h11
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c4881 h h13 t h1 h4
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p false 1 5 := fun t => c6637 h t h13 h10 h9 h7 _x5 h1 h2 h4 _x17 _x6
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c563 h h6 h15 t h9 h17 h11
  have h19 : ¬ p true 4 6 := fun t => c571 h h6 h15 h5 h17 h9 t
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h21 : ¬ p false 1 2 := fun t => c22 h _x5 h1 t h2 h20 h7
  have h22 : p true 1 2 := Classical.byContradiction (fun t => c7 h h21 t)
  have h23 : ¬ p true 2 6 := fun t => c363 h h6 h15 h5 h17 h22 t
  have h24 : ¬ p true 2 5 := fun t => c347 h h6 h15 _x29 h22 t h11
  have h25 : ¬ p true 2 3 := fun t => c355 h h6 h15 t h22 h17 h11
  exact c1493 h h3 h25 h24 h23 h12 h18 _x40 h19
theorem c6639 (_x16 : p false 3 4) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c551 h _x27 _x24 _x29 t _x40 _x42
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 4 6 := fun t => c555 h _x27 _x24 _x29 _x31 _x40 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c176 h h2 _x1 h1 h4 t _x12
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 0 4 := fun t => c603 h _x27 t _x40 _x31 _x29 h6
  have h8 : ¬ p false 2 5 := fun t => c50 h _x5 _x1 h1 _x16 _x12 t
  have h9 : ¬ p false 1 6 := fun t => c188 h h2 _x1 t h4 _x16 _x12
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 2 6 := fun t => c351 h _x27 _x24 _x29 _x31 h10 t
  have h13 : ¬ p true 1 2 := fun t => c347 h _x27 _x24 _x29 t h10 _x42
  have h14 : ¬ p true 3 4 := fun t => c567 h _x27 _x24 t _x40 _x31 h11
  have h15 : ¬ p true 2 3 := fun t => c359 h _x27 _x24 t h10 _x31 h11
  exact c1505 h _x23 h13 h15 h12 h7 h0 h14 h3
theorem c6640 (_x14 : p false 2 5) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c402 h _x5 _x1 _x9 _x20 t _x14
  have h1 : ¬ p false 2 4 := fun t => c422 h _x5 _x1 _x11 _x20 t _x14
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  exact c695 h _x27 _x24 _x38 _x40 h3 h2
theorem c6641 (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c6638 h t _x5 _x17 _x6 _x29)
  have h2 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p true 4 6 := fun t => c555 h h8 h9 _x29 _x31 h1 t
  have h11 : ¬ p true 1 4 := fun t => c551 h h8 h9 _x29 t h1 h0
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : ¬ p false 3 6 := fun t => c176 h h6 h3 h13 h12 t h4
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c603 h h8 t h1 _x31 _x29 h15
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c6616 h h17 h13 t _x5 _x17 _x6 _x29
  have h19 : ¬ p false 3 4 := fun t => c6639 h t h9 h0 _x31 h1 _x5 h3 h4 h5 h8 _x29
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c567 h h8 h9 h20 h1 _x31 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 1 3 := fun t => c204 h h17 h6 h4 t h22 h12
  have h24 : ¬ p false 2 5 := fun t => c6640 h t h22 h13 h12 h9 h1 _x5 h3 h7 h8
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h24 t)
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c1672 h _x3 h23 h19 h14 t h24 h18 _x21)
  have h27 : ¬ p true 2 6 := fun t => c351 h h8 h9 _x29 _x31 h25 t
  have h28 : ¬ p false 2 6 := fun t => c462 h _x5 h6 t h12 h13 h26
  exact c15 h h28 h27
theorem c6642 (_x21 : ¬ p false 5 6) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c6638 h t _x5 _x17 _x6 _x29)
  have h1 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c6641 h t _x21 _x31 _x5 _x17 _x6 _x29)
  have h10 : ¬ p false 0 4 := fun t => c4881 h t h9 h2 h5
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c605 h h7 h11 h0 h6 _x29 t
  have h13 : ¬ p true 3 6 := fun t => c603 h h7 h11 h0 _x31 _x29 t
  have h14 : ¬ p true 1 4 := fun t => c587 h h7 h11 t _x29 h6 h8
  have h15 : ¬ p true 3 4 := fun t => c595 h h7 h11 t _x29 _x31 h8
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h20 : ¬ p false 4 6 := fun t => c176 h h5 h2 h18 t h17 h3
  have h21 : ¬ p false 2 6 := fun t => c172 h h5 h2 h18 h19 h17 t
  have h22 : ¬ p false 2 5 := fun t => c302 h _x5 h2 h16 h17 h3 t
  exact c4960 h h6 h20 h22 h21 h9 h5 h2
theorem c6643 (_x16 : p false 3 4) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 h1 h0
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c605 h _x27 h3 _x40 _x38 _x29 t
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c356 h _x5 _x3 _x12 t h5 _x21
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c483 h _x27 h3 _x40 _x31 h7 t
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c306 h _x3 h1 h5 _x21 t _x12
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c603 h _x27 h3 _x40 _x31 _x29 t
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c624 h _x5 h0 _x12 _x16 t _x21
  have h15 : ¬ p false 1 4 := fun t => c516 h _x5 h1 t _x16 h13 _x21
  have h16 : ¬ p false 2 4 := fun t => c180 h _x3 h1 h5 h9 t _x16
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h20 : ¬ p true 0 5 := fun t => c615 h _x27 t _x38 _x29 h18 h17
  have h21 : ¬ p true 5 6 := fun t => c587 h _x27 h3 h18 _x29 _x38 t
  exact c3624 h h20 _x23 _x22 h12 _x31 _x40 h19 h4 _x29 h21 h8 h11
theorem c6644 (_x3 : p false 0 3) (_x21 : p false 5 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 h0 h1
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c605 h _x27 h3 _x40 _x38 _x29 t
  have h5 : ¬ p true 3 6 := fun t => c603 h _x27 h3 _x40 _x31 _x29 t
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h7 : ¬ p false 2 5 := fun t => c306 h _x3 h0 h6 _x21 t _x12
  have h8 : ¬ p false 1 2 := fun t => c356 h _x5 _x3 _x12 t h6 _x21
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h11 : ¬ p true 0 3 := fun t => c109 h h3 t _x29 h10 h9 _x40
  have h12 : ¬ p true 2 6 := fun t => c483 h _x27 h3 _x40 _x31 h10 t
  have h13 : ¬ p false 3 4 := fun t => c6643 h t _x3 _x21 _x31 _x40 _x5 _x22 _x12 _x23 _x38 _x27 _x29
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c595 h _x27 h3 h14 _x29 _x31 t
  have h16 : ¬ p true 0 5 := fun t => c139 h t h3 h14 _x29 h10 h9
  exact c1155 h _x22 _x23 h11 h16 h4 h12 h5 h15
theorem c6645 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c555 h _x27 _x24 _x29 _x31 _x40 t
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 3 4 := fun t => c624 h _x5 _x2 _x12 t h1 _x21
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c567 h _x27 _x24 h3 _x40 _x31 t
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c603 h _x27 _x25 _x40 _x31 _x29 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 1 2 := fun t => c264 h _x5 _x1 t _x12 h7 _x21
  have h9 : ¬ p false 2 5 := fun t => c302 h _x5 _x1 h5 h7 _x12 t
  have h10 : ¬ p false 1 4 := fun t => c176 h _x2 _x1 t h1 h7 _x12
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  exact c129 h _x25 _x24 _x38 h12 h11 h13
theorem c6646 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 3 4 := fun t => c624 h _x5 _x2 _x12 t h1 _x21
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : ¬ p false 1 2 := fun t => c264 h _x5 h4 t _x12 _x18 _x21
  have h6 : ¬ p false 2 5 := fun t => c302 h _x5 h4 h0 _x18 _x12 t
  have h7 : ¬ p false 1 4 := fun t => c176 h _x2 h4 t h1 _x18 _x12
  have h8 : ¬ p false 2 4 := fun t => c708 h _x5 _x4 t _x12 _x18 _x21
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h13 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 h3 h11 h9 t
  have h14 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 _x29 h9 h10 t
  exact c3155 h _x24 _x22 h14 _x38 h11 _x32 h12 _x31 h13 _x41 h10 _x29
theorem c6647 (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 _x29 _x28 _x35 t
  have h1 : ¬ p true 0 5 := fun t => c375 h _x27 t _x35 _x28 _x29 _x39
  exact c1149 h _x22 _x23 _x25 h1 _x32 _x36 _x41 h0
theorem c6648 (_x35 : p true 2 5) (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 4 6 := fun t => c555 h _x27 _x24 _x29 _x31 _x40 t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p true 2 6 := fun t => c351 h _x27 _x24 _x29 _x31 _x35 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 1 2 := fun t => c6647 h t h4 _x35 _x39 _x25 _x32 h1 _x24 _x22 _x23 _x27 _x29
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c468 h _x5 h0 t h7 h5 _x21
  have h9 : ¬ p false 2 4 := fun t => c384 h _x5 h3 h7 t h2 _x21
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : ¬ p true 5 6 := fun t => c551 h _x27 _x24 _x29 h10 _x40 t
  exact c3155 h _x24 _x22 h12 _x38 h10 _x32 h11 _x31 h4 h1 _x35 _x29
theorem c6649 (_x31 : p true 1 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c6638 h t _x5 _x17 _x6 _x29)
  have h1 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c6642 h t _x31 _x5 _x17 _x6 _x29)
  have h9 : ¬ p false 0 3 := fun t => c6644 h t h8 _x31 h0 _x5 h1 h3 h4 h6 h7 _x29
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c555 h h7 h10 _x29 _x31 h0 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c624 h _x5 h5 h3 t h12 h8
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c567 h h7 h10 h14 h0 _x31 t
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p true 0 4 := fun t => c6645 h t h10 h8 _x31 h0 _x5 h2 h3 h5 h6 h7 _x29
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c6646 h t h18 h15 h11 h10 h8 _x31 _x5 h1 h3 h5 h6 h7 _x29
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 2 5 := fun t => c6648 h t h20 h17 h15 h10 h8 _x31 h0 _x5 h1 h4 h6 h7 _x29
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h23 : ¬ p false 1 4 := fun t => c404 h h5 h2 t h12 h8 h22
  have h24 : ¬ p false 2 4 := fun t => c422 h _x5 h2 h16 h12 t h22
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h27 : ¬ p true 0 5 := fun t => c619 h h7 t h0 h25 _x29 h20
  have h28 : ¬ p true 5 6 := fun t => c551 h h7 h10 _x29 h25 h0 t
  have h29 : ¬ p true 2 6 := fun t => c231 h h7 h10 _x29 h25 h26 t
  exact c1149 h h1 h4 h17 h27 h15 h29 h11 h28
theorem c6650 (_x11 : p false 1 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 3 6 := fun t => c296 h _x2 _x1 _x10 _x21 t _x12
  have h2 : ¬ p false 1 3 := fun t => c324 h _x5 _x2 _x12 t _x11 _x21
  have h3 : ¬ p false 4 6 := fun t => c452 h _x4 _x2 _x14 _x10 _x11 t
  have h4 : ¬ p false 1 4 := fun t => c456 h _x4 _x2 _x14 _x21 _x11 t
  have h5 : ¬ p false 2 4 := fun t => c426 h _x4 _x1 _x11 _x21 _x14 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c1622 h _x3 h2 _x17 h1 h4 h5 t h3)
  exact c6203 h _x11 _x4 h0 h6 _x21 h7 _x1 _x2 _x27 _x29
theorem c6651 (_x14 : p false 2 5) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 1 5 := fun t => c6649 h t _x5 _x17 _x6 _x29
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c6638 h t _x5 _x17 _x6 _x29)
  have h4 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p false 3 4 := fun t => c58 h _x4 h5 h2 _x14 h6 t
  have h12 : ¬ p false 1 6 := fun t => c6650 h t _x14 _x4 _x3 _x21 h2 _x5 h5 h6 h8 _x17 h10 _x29
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c575 h h10 h0 h9 h3 t h13
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c404 h h8 h5 h15 t _x21 _x14
  have h17 : ¬ p false 2 6 := fun t => c464 h _x4 h8 t _x21 h2 h15
  have h18 : ¬ p false 1 3 := fun t => c132 h _x5 _x4 h15 t h6 _x14
  exact c1726 h _x3 h18 h11 _x17 _x6 h12 h17 h16
theorem c6652 (_x9 : p false 1 4) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c464 h _x4 _x2 t _x21 _x10 _x9
  have h1 : ¬ p false 3 4 := fun t => c86 h _x5 _x2 _x12 t _x9 _x10
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c687 h _x27 _x24 h3 _x40 _x35 h2
theorem c6653 (_x25 : ¬ p true 0 4) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 1 5 := fun t => c6649 h t _x5 _x17 _x6 _x29
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c296 h h7 h4 h2 _x21 t h5
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c6638 h t _x5 _x17 _x6 _x29)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h14 : ¬ p false 2 5 := fun t => c6651 h t h13 _x3 _x21 _x5 _x17 _x6 _x29
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p false 1 4 := fun t => c6652 h t h15 h13 h0 _x21 h2 h10 _x5 h5 h7 h12
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c619 h h12 t h10 h17 _x29 h9
  have h19 : ¬ p true 5 6 := fun t => c551 h h12 h0 _x29 h17 h10 t
  have h20 : ¬ p true 1 6 := fun t => c575 h h12 h0 h11 h10 h17 t
  have h21 : ¬ p true 2 6 := fun t => c821 h h17 _x29 h9 t h15 h10
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c1149 h h3 h6 _x25 h18 h20 h21 t h19)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h25 : ¬ p true 2 4 := fun t => c691 h h12 h0 h11 h15 t h22
  have h26 : ¬ p false 2 4 := fun t => c480 h _x5 h13 t h24 h23 h2
  exact c13 h h26 h25
theorem c6654 (_x35 : p true 2 5) (_x8 : ¬ p false 1 3) (_x25 : p true 0 4) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 1 6 := fun t => c605 h _x27 _x25 _x40 h0 _x29 t
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 1 2 := fun t => c109 h _x25 h3 _x29 t _x35 _x40
  have h6 : ¬ p true 2 4 := fun t => c711 h _x27 _x25 t _x35 h0 h4
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 h2 _x21 t h8
  have h10 : ¬ p false 1 4 := fun t => c444 h _x5 _x2 h8 t h2 _x21
  have h11 : ¬ p false 4 6 := fun t => c384 h _x5 _x1 h7 h8 t _x21
  have h12 : ¬ p false 0 4 := fun t => c476 h _x5 t h8 h7 h2 _x21
  exact c1624 h _x3 _x8 _x17 _x18 h12 h10 h9 h11
theorem c6655 (_x13 : p false 2 4) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x8 : ¬ p false 1 3) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 _x11 _x21 t _x13
  have h1 : ¬ p false 4 6 := fun t => c448 h _x5 _x2 _x13 t _x11 _x10
  exact c1624 h _x3 _x8 _x17 _x18 _x4 _x9 h0 h1
theorem c6656 (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c6655 h t _x9 _x4 _x8 _x11 _x3 _x18 _x21 _x10 _x5 _x1 _x2 _x17
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1625 h _x3 _x8 _x17 _x18 _x4 _x9 h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c1626 h _x3 _x8 _x17 _x18 _x4 _x9 h0 t)
  exact c424 h _x2 _x1 _x11 h1 h2 _x14
theorem c6657 (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c6649 h t _x5 _x17 _x6 _x29
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c296 h h6 h3 h1 _x21 t h4
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c6638 h t _x5 _x17 _x6 _x29)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c6653 h t _x3 _x21 _x5 _x17 _x6 _x29)
  have h13 : ¬ p true 1 6 := fun t => c605 h h10 h12 h8 h9 _x29 t
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c324 h _x5 h6 h4 t h14 _x21
  have h16 : ¬ p true 2 5 := fun t => c6654 h t h15 h12 _x3 h7 _x21 h8 _x5 h3 h6 _x17 h10 _x29
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c6650 h h14 h17 t _x3 _x21 h1 _x5 h3 h4 h6 _x17 h10 _x29
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c6656 h t h18 h17 h15 h14 _x3 h7 _x21 h1 _x5 h3 h6 _x17)
  have h20 : ¬ p false 4 6 := fun t => c404 h h6 h3 h19 t _x21 h17
  have h21 : ¬ p false 2 4 := fun t => c444 h _x5 h6 t h19 h14 _x21
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c1623 h _x3 h15 _x17 h7 h18 h21 t h20)
  have h24 : ¬ p true 2 6 := fun t => c695 h h10 h11 h9 h8 h22 t
  have h25 : ¬ p false 2 6 := fun t => c458 h _x5 h6 t h14 h19 h23
  exact c15 h h25 h24
theorem c6658 (_x21 : p false 5 6) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c6649 h t _x5 _x17 _x6 _x29
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c6638 h t _x5 _x17 _x6 _x29)
  have h3 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p false 3 6 := fun t => c296 h h7 h4 h1 _x21 t h5
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c6657 h t _x21 _x5 _x17 _x6 _x29)
  have h13 : ¬ p false 0 4 := fun t => c4881 h t h12 h4 h7
  have h14 : ¬ p false 2 6 := fun t => c294 h h12 h4 h1 _x21 t h5
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : ¬ p true 1 6 := fun t => c605 h h9 h15 h2 h8 _x29 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 2 5 := fun t => c306 h h12 h4 h17 _x21 t h5
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c5002 h h10 t h18 h14 h12 h7 h4)
  have h21 : ¬ p true 2 4 := fun t => c711 h h9 h15 t h19 h8 h11
  have h22 : ¬ p false 2 4 := fun t => c672 h _x5 h12 h5 t h20 _x21
  exact c13 h h22 h21
theorem c6659 (_x3 : p false 0 3) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c6658 h t _x5 _x17 _x6 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p true 1 5 := fun t => c6649 h t _x5 _x17 _x6 _x29
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c6638 h t _x5 _x17 _x6 _x29)
  have h5 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h8 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p false 0 4 := fun t => c4881 h t _x3 h6 h9
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c605 h h11 h13 h4 h10 _x29 t
  have h15 : ¬ p true 1 4 := fun t => c587 h h11 h13 t _x29 h10 h1
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : ¬ p false 3 6 := fun t => c328 h _x5 h9 h7 t h16 h3
  have h19 : ¬ p false 2 6 := fun t => c360 h _x5 _x3 h7 t h16 h3
  have h20 : ¬ p false 2 4 := fun t => c118 h _x5 _x3 h7 t h17 h3
  have h21 : ¬ p false 3 4 := fun t => c86 h _x5 h9 h7 t h17 h3
  have h22 : ¬ p false 4 5 := fun t => c6619 h h21 h19 h0 h17 t _x5 _x17 _x6 _x29
  exact c1818 h h12 h20 h21 h22 _x6 h19 h18 h0
theorem c6660 (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c6649 h t _x5 _x17 _x6 _x29
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c6658 h t _x5 _x17 _x6 _x29
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c6638 h t _x5 _x17 _x6 _x29)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p false 0 3 := fun t => c6659 h t _x5 _x17 _x6 _x29
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c551 h h8 h10 _x29 t h7 h6
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c86 h _x5 h4 h2 t h12 h1
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h17 : ¬ p true 1 6 := fun t => c605 h h8 h16 h7 h15 _x29 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c328 h _x5 h4 h2 t h18 h1
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c2332 h h14 h15 h6 t h7 h20
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h23 : ¬ p false 2 4 := fun t => c448 h _x5 h4 t h22 h18 h1
  have h24 : ¬ p false 2 6 := fun t => c462 h _x5 h4 t h22 h12 h1
  have h25 : ¬ p false 4 5 := fun t => c6619 h h13 h24 h5 h12 t _x5 _x17 _x6 _x29
  exact c1818 h _x4 h23 h13 h25 _x6 h24 h19 h5
theorem c6661 (_x11 : p false 1 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c86 h _x5 _x2 _x12 t _x9 _x10
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : ¬ p false 3 6 := fun t => c328 h _x5 _x2 _x12 t _x11 _x10
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 4 6 := fun t => c2332 h h1 _x38 _x42 t _x40 h3
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c452 h _x4 _x2 t _x10 _x11 h5
  have h7 : ¬ p false 2 6 := fun t => c462 h _x5 _x2 t h5 _x9 _x10
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  exact c687 h _x27 _x24 h1 _x40 h8 h9
theorem c6662 (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c6638 h t _x5 _x17 _x6 _x29)
  have h6 : ¬ p true 1 5 := fun t => c6649 h t _x5 _x17 _x6 _x29
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c6658 h t _x5 _x17 _x6 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c6659 h t _x5 _x17 _x6 _x29
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c551 h h0 h11 _x29 t h5 h9
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c6660 h t _x5 _x17 _x6 _x29)
  have h15 : ¬ p false 1 6 := fun t => c6661 h t h14 h13 h11 h9 h7 h5 _x5 h4 h3 h1 h0
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p false 3 4 := fun t => c86 h _x5 h3 h4 t h13 h7
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c1725 h h10 t h17 _x17 _x6 h15 _x15 h8)
  have h20 : ¬ p true 2 4 := fun t => c815 h h16 _x29 h1 h5 t h18
  have h21 : ¬ p false 2 4 := fun t => c136 h _x5 h14 t h4 h19 h7
  exact c13 h h21 h20
theorem c6663 (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c6638 h t _x5 _x17 _x6 _x29)
  have h6 : ¬ p true 1 5 := fun t => c6649 h t _x5 _x17 _x6 _x29
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c6658 h t _x5 _x17 _x6 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c6659 h t _x5 _x17 _x6 _x29
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c551 h h4 h11 _x29 t h5 h9
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c86 h _x5 h2 h0 t h13 h7
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c6660 h t _x5 _x17 _x6 _x29)
  have h17 : ¬ p false 1 6 := fun t => c6661 h t h16 h13 h11 h9 h7 h5 _x5 h0 h2 h3 h4
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c6662 h t _x5 _x17 _x6 _x29)
  have h19 : ¬ p false 4 6 := fun t => c462 h _x5 h2 h18 t h13 h7
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c1724 h h10 t h14 _x17 _x6 h17 h19 h8)
  have h22 : ¬ p true 3 6 := fun t => c2332 h h15 h3 h9 h20 h5 t
  have h23 : ¬ p false 3 6 := fun t => c222 h h16 h2 h18 t h21 h13
  exact c18 h h23 h22
theorem c6664 (_x40 : p true 4 5) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 h0
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 1 4 := fun t => c551 h _x27 h2 _x29 t _x40 _x42
  have h4 : ¬ p true 0 4 := fun t => c605 h _x27 t _x40 _x38 _x29 _x32
  have h5 : ¬ p true 3 4 := fun t => c621 h _x27 _x26 _x40 t _x29 _x32
  have h6 : ¬ p true 4 6 := fun t => c559 h _x26 h2 _x29 _x32 t _x40
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h8 : ¬ p false 2 5 := fun t => c58 h _x4 _x1 _x10 t _x12 h7
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c347 h _x27 h2 _x29 t h9 _x42
  have h11 : ¬ p true 2 3 := fun t => c377 h _x27 _x26 h9 t _x29 _x32
  have h12 : ¬ p true 2 6 := fun t => c353 h _x26 h2 _x29 _x32 t h9
  exact c1505 h _x23 h10 h11 h12 h4 h3 h5 h6
theorem c6665 (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c4881 h _x4 t h3 h1
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h12 : ¬ p true 4 5 := fun t => c6664 h t h11 _x10 _x4 h5 h7 h3 h8 h0 h9 h10 _x29
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c68 h h1 h3 _x10 h13 t h8
  have h15 : ¬ p false 1 3 := fun t => c84 h _x4 h1 h8 t _x10 h13
  have h16 : ¬ p false 2 6 := fun t => c6636 h t h15 h14 _x10 _x4 _x21 h13 h3 h1 _x17 _x6
  exact c1725 h h4 h15 h14 _x17 _x6 _x11 h16 _x21
theorem c6666 (_x40 : ¬ p true 4 5) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c6665 h t _x10 _x4 _x21 _x17 _x6 _x29)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c4881 h _x4 t h4 h2
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : ¬ p false 2 6 := fun t => c460 h _x4 h2 t h0 _x10 h12
  have h14 : ¬ p false 3 4 := fun t => c68 h h2 h4 _x10 h12 t h9
  have h15 : ¬ p false 1 3 := fun t => c84 h _x4 h2 h9 t _x10 h12
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c1723 h h5 h15 h14 _x17 _x6 h13 t _x21)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h19 : ¬ p true 1 2 := fun t => c379 h h11 h8 h10 _x29 t h16
  have h20 : ¬ p true 2 4 := fun t => c737 h h11 h8 h10 h18 t h16
  have h21 : ¬ p false 2 5 := fun t => c452 h _x4 h2 t _x10 h0 h17
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h23 : ¬ p true 4 6 := fun t => c689 h h8 h6 h18 t h16 h22
  have h24 : ¬ p true 1 6 := fun t => c353 h h8 h6 _x29 t h16 h22
  have h25 : ¬ p true 1 5 := fun t => c351 h h11 h6 _x29 t h22 h16
  have h26 : ¬ p true 0 4 := fun t => c719 h h11 t h18 h10 h22 h16
  exact c1299 h h3 h19 h25 h24 h26 h20 _x40 h23
theorem c6667 (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x40 : p true 4 5) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 4 6 := fun t => c2317 h h3 h4 _x38 h0 _x40 t h2
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 2 5 := fun t => c452 h _x4 _x2 t _x10 _x11 h6
  have h8 : ¬ p false 1 3 := fun t => c204 h _x4 _x2 _x12 t _x11 h6
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c1673 h _x3 h8 _x16 _x18 _x5 h7 t _x21)
  have h11 : ¬ p true 2 6 := fun t => c687 h _x27 h1 h4 _x40 h9 t
  have h12 : ¬ p false 2 6 := fun t => c460 h _x4 _x2 t _x11 _x10 h10
  exact c15 h h12 h11
theorem c6668 (_x10 : p false 1 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c4881 h _x4 t h3 h1
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c6665 h t _x10 _x4 _x21 _x17 _x6 _x29)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c6666 h t _x10 _x4 _x21 _x17 _x6 _x29)
  have h13 : ¬ p true 1 4 := fun t => c551 h h10 h5 _x29 t h12 h6
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c208 h _x4 h1 h8 t h11 h14
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c6667 h t h15 h12 h11 _x10 h4 _x4 _x21 h7 h8 h1 h9 h10)
  have h17 : ¬ p false 4 5 := fun t => c68 h h1 h3 _x10 t h16 h8
  have h18 : ¬ p false 2 5 := fun t => c58 h _x4 h3 _x10 t h8 h16
  have h19 : ¬ p false 4 6 := fun t => c188 h h1 h3 h11 t h16 h8
  have h20 : ¬ p false 2 6 := fun t => c178 h _x4 h3 h11 t h8 h16
  exact c1868 h h7 h18 _x17 h17 _x6 h20 h15 h19
theorem c6669 (_x40 : p true 4 5) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 1 4 := fun t => c551 h _x27 h2 _x29 t _x40 h3
  have h5 : ¬ p true 4 6 := fun t => c555 h _x27 h2 _x29 h0 _x40 t
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h8 : ¬ p false 3 6 := fun t => c208 h _x4 _x2 _x12 t _x11 h6
  have h9 : ¬ p false 3 4 := fun t => c188 h _x2 _x1 _x11 h7 t _x12
  have h10 : ¬ p false 1 3 := fun t => c204 h _x4 _x2 _x12 t _x11 h7
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c1675 h h1 h10 h9 h8 _x5 _x10 t _x21)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c1674 h h1 h10 h9 h8 _x5 _x10 t _x21)
  exact c424 h _x2 _x1 _x11 h7 h12 h11
theorem c6670 (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c6669 h t _x11 _x10 _x4 _x21 _x5 _x1 _x12 _x2 _x27 _x29
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : ¬ p true 4 6 := fun t => c611 h _x27 h6 h2 _x29 h7 t
  have h9 : ¬ p true 1 4 := fun t => c563 h _x27 h4 h7 t h2 h5
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : ¬ p false 1 3 := fun t => c204 h _x4 _x2 _x12 t _x11 h10
  have h13 : ¬ p false 2 5 := fun t => c424 h _x2 _x1 _x11 h10 h1 t
  have h14 : ¬ p false 3 6 := fun t => c208 h _x4 _x2 _x12 t _x11 h11
  exact c1675 h h3 h12 _x16 h14 _x5 _x10 h13 _x21
theorem c6671 (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 h1
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 4 5 := fun t => c6669 h t _x11 _x10 _x4 _x21 _x5 _x1 _x12 h1 _x27 _x29
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c6670 h t _x11 _x10 _x4 _x21 _x5 _x1 _x12 h1 _x27 _x29)
  have h8 : ¬ p false 4 6 := fun t => c188 h h1 _x1 _x11 t h7 _x12
  have h9 : ¬ p false 2 6 := fun t => c178 h _x4 _x1 _x11 t _x12 h7
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : ¬ p true 1 4 := fun t => c571 h _x27 h3 _x38 h0 t h10
  have h13 : ¬ p true 3 4 := fun t => c611 h _x27 h5 h0 _x29 t h10
  have h14 : ¬ p true 0 4 := fun t => c557 h t h3 _x29 h0 h4 h10
  have h15 : ¬ p true 2 5 := fun t => c351 h _x27 h3 _x29 h0 t h11
  have h16 : ¬ p true 2 3 := fun t => c373 h _x27 h5 h0 _x29 t h11
  exact c6567 h h16 h14 h12 h15 h6 h0 h13 h3 _x23 _x38 _x27
theorem c6672 (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c379 h _x27 _x26 _x38 _x29 t _x36
  have h1 : ¬ p true 2 5 := fun t => c351 h _x27 _x24 _x29 _x31 t _x36
  have h2 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 _x31 _x29 t _x36
  exact c1511 h _x23 h0 h2 h1 _x25 _x30 _x37 _x40
theorem c6673 (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c555 h _x27 _x24 _x29 _x31 t _x41
  have h1 : ¬ p true 1 4 := fun t => c571 h _x27 _x24 _x38 _x31 t _x41
  have h2 : ¬ p true 3 4 := fun t => c611 h _x27 _x26 _x31 _x29 t _x41
  have h3 : ¬ p true 0 4 := fun t => c557 h t _x24 _x29 _x31 _x42 _x41
  have h4 : ¬ p true 2 6 := fun t => c6672 h t h3 h2 h1 h0 _x31 _x24 _x26 _x23 _x38 _x27 _x29
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c6567 h t h3 h1 _x35 h0 _x31 h2 _x24 _x23 _x38 _x27)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c6153 h h1 h0 h3 h4 _x26 _x35 t _x31 _x23 _x27 _x29)
  exact c355 h _x27 _x24 h5 h6 _x31 _x42
theorem c6674 (_x41 : p true 4 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c555 h _x27 _x24 _x29 _x31 t _x41
  have h1 : ¬ p true 1 4 := fun t => c571 h _x27 _x24 _x38 _x31 t _x41
  have h2 : ¬ p true 3 4 := fun t => c611 h _x27 _x26 _x31 _x29 t _x41
  have h3 : ¬ p true 0 4 := fun t => c557 h t _x24 _x29 _x31 _x42 _x41
  have h4 : ¬ p true 2 6 := fun t => c6672 h t h3 h2 h1 h0 _x31 _x24 _x26 _x23 _x38 _x27 _x29
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c6673 h t _x41 _x31 _x24 _x42 _x26 _x23 _x38 _x27 _x29)
  have h6 : ¬ p true 1 2 := fun t => c347 h _x27 _x24 _x29 t h5 _x42
  have h7 : ¬ p true 2 3 := fun t => c377 h _x27 _x26 h5 t _x29 _x32
  exact c1506 h _x23 h6 h7 h4 h3 h1 h2 h0
theorem c6675 (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c347 h _x27 _x24 _x29 t _x35 _x42
  have h1 : ¬ p true 2 3 := fun t => c377 h _x27 _x26 _x35 t _x29 _x32
  exact c1502 h _x23 h0 h1 _x36 _x30 _x37 _x40 _x41
theorem c6676 (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 2 5 := fun t => c6675 h t _x36 _x40 _x37 _x30 _x41 _x32 _x24 _x42 _x26 _x23 _x27 _x29
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c1492 h _x23 t h1 _x36 _x30 _x37 _x40 _x41)
  exact c6156 h _x41 _x37 _x40 _x30 h0 _x31 _x39 _x1 h2 h3 _x23 _x27 _x29
theorem c6677 (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c6674 h t _x32 _x31 _x24 _x42 _x26 _x23 _x38 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c6676 h t _x40 _x37 _x39 _x30 h0 _x32 _x31 _x24 _x42 _x26 _x1 _x23 _x27 _x29)
  have h2 : ¬ p true 1 2 := fun t => c379 h _x27 _x26 _x38 _x29 t h1
  have h3 : ¬ p true 2 5 := fun t => c351 h _x27 _x24 _x29 _x31 t h1
  have h4 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 _x31 _x29 t h1
  exact c1507 h _x23 h2 h4 h3 _x30 _x37 _x40 h0
theorem c6678 (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c379 h _x27 _x26 _x38 _x29 t _x36
  have h1 : ¬ p true 2 5 := fun t => c351 h _x27 _x24 _x29 _x31 t _x36
  have h2 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 _x31 _x29 t _x36
  exact c1510 h _x23 h0 h2 h1 _x25 _x30 _x37 _x41
theorem c6679 (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c6152 h _x40 _x25 _x36 _x26 _x35 _x32 t _x24 _x42 _x31 _x23 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1495 h _x23 t _x35 _x36 _x25 _x30 _x37 _x41)
  exact c355 h _x27 _x24 h1 h0 _x31 _x42
theorem c6680 (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x29 : p true 1 3) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c6679 h t _x36 _x25 _x40 _x37 _x30 _x41 _x32 _x31 _x24 _x42 _x26 _x23 _x27 _x29)
  have h1 : ¬ p true 1 2 := fun t => c347 h _x27 _x24 _x29 t h0 _x42
  have h2 : ¬ p true 2 3 := fun t => c377 h _x27 _x26 h0 t _x29 _x32
  exact c1505 h _x23 h1 h2 _x36 _x25 _x30 _x37 _x41
theorem c6681 (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c6674 h t _x32 _x31 _x24 _x42 _x26 _x23 _x38 _x27 _x29
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c6677 h t _x37 _x39 _x30 _x32 _x31 _x24 _x42 _x26 _x1 _x23 _x38 _x27 _x29)
  have h2 : ¬ p true 0 4 := fun t => c605 h _x27 t h1 _x38 _x29 _x32
  have h3 : ¬ p true 2 6 := fun t => c6678 h t h2 _x37 _x30 h0 _x31 _x24 _x26 _x23 _x38 _x27 _x29
  exact c6680 h h3 h2 _x29 h1 _x37 _x30 h0 _x32 _x31 _x24 _x42 _x26 _x23 _x27
theorem c6682 (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c347 h _x27 _x24 _x29 t _x35 _x42
  have h1 : ¬ p true 2 3 := fun t => c377 h _x27 _x26 _x35 t _x29 _x32
  exact c1504 h _x23 h0 h1 _x36 _x25 _x30 _x40 _x41
theorem c6683 (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c6674 h t _x32 _x31 _x24 _x42 _x26 _x23 _x38 _x27 _x29
  have h1 : ¬ p true 2 5 := fun t => c6682 h t _x36 _x25 _x40 _x30 h0 _x32 _x24 _x42 _x26 _x23 _x27 _x29
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c6518 h _x36 _x32 _x29 _x31 h1 t h0 _x30 _x24 _x23 _x38 _x27)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c1494 h _x23 t h1 _x36 _x25 _x30 _x40 h0)
  exact c355 h _x27 _x24 h3 h2 _x31 _x42
theorem c6684 (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c6674 h t _x32 _x31 _x24 _x42 _x26 _x23 _x38 _x27 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 3 6 := fun t => c176 h h2 _x1 h3 h1 t _x12
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c6681 h t h5 _x30 _x32 _x31 _x24 _x42 _x26 _x1 _x23 _x38 _x27 _x29)
  have h7 : ¬ p true 4 5 := fun t => c621 h _x27 _x26 t h6 _x29 _x32
  have h8 : ¬ p true 0 4 := fun t => c595 h _x27 t h6 _x29 _x31 _x42
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c6683 h t h8 h7 _x30 _x32 _x31 _x24 _x42 _x26 _x23 _x38 _x27 _x29)
  have h10 : ¬ p true 1 2 := fun t => c379 h _x27 _x26 _x38 _x29 t h9
  have h11 : ¬ p true 2 5 := fun t => c351 h _x27 _x24 _x29 _x31 t h9
  have h12 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 _x31 _x29 t h9
  exact c1509 h _x23 h10 h12 h11 h8 _x30 h7 h0
theorem c6685 (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c379 h _x27 _x26 _x38 _x29 t _x36
  have h1 : ¬ p true 2 5 := fun t => c351 h _x27 _x24 _x29 _x31 t _x36
  have h2 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 _x31 _x29 t _x36
  exact c1508 h _x23 h0 h2 h1 _x25 _x37 _x40 _x41
theorem c6686 (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c1498 h _x23 t _x35 _x36 _x25 _x37 _x40 _x41)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1493 h _x23 t _x35 _x36 _x25 _x37 _x40 _x41)
  exact c355 h _x27 _x24 h1 h0 _x31 _x42
theorem c6687 (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p false 0 3 := fun t => c4881 h _x4 t h4 h7
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p false 1 5 := fun t => c6668 h t _x4 _x21 _x17 _x6 _x29
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p false 1 6 := fun t => c6671 h t h12 _x4 _x21 h1 h4 h5 h6 h8 h9 _x29
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c6674 h t h15 h13 h11 h0 h2 h6 h8 h9 _x29
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c6684 h t h15 h13 h11 h0 h2 h4 h5 h6 h8 h9 _x29)
  have h18 : ¬ p true 4 5 := fun t => c551 h h9 h11 _x29 h17 t h0
  have h19 : ¬ p true 0 4 := fun t => c587 h h9 t h17 _x29 h8 h0
  have h20 : ¬ p true 3 4 := fun t => c563 h h9 h11 t h17 h13 h0
  have h21 : ¬ p true 2 6 := fun t => c6685 h t h20 h19 h18 h16 h13 h11 h2 h6 h8 h9 _x29
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c6686 h t h21 h20 h19 h18 h16 h13 h11 h0 h6 h9)
  have h23 : ¬ p true 1 2 := fun t => c347 h h9 h11 _x29 t h22 h0
  have h24 : ¬ p true 2 3 := fun t => c377 h h9 h2 h22 t _x29 h15
  exact c1503 h h6 h23 h24 h21 h19 h20 h18 h16
theorem c6688 (_x31 : p true 1 5) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c587 h _x27 _x25 t _x29 _x38 _x42
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 3 4 := fun t => c595 h _x27 _x25 t _x29 _x31 _x42
  have h3 : ¬ p true 1 6 := fun t => c6684 h h0 t _x31 _x24 _x42 _x26 _x1 _x12 _x23 _x38 _x27 _x29
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  exact c188 h h1 _x1 h5 _x20 h4 _x12
theorem c6689 (_x16 : p false 3 4) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c188 h _x2 _x1 t _x20 _x16 _x12
  have h1 : ¬ p false 4 5 := fun t => c68 h _x2 _x1 _x10 t _x16 _x12
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c605 h _x27 _x25 h3 _x38 _x29 h2
theorem c6690 (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c2156 h t _x32 _x31 _x24 _x22 _x25 _x23 _x30 _x36 _x39 _x42)
  have h1 : ¬ p true 2 4 := fun t => c671 h _x27 _x24 h0 t _x40 _x42
  have h2 : ¬ p true 2 5 := fun t => c723 h _x27 _x25 _x40 t h0 _x39
  exact c1193 h _x22 _x30 _x31 _x32 _x23 h1 h2 _x36
theorem c6691 (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c6690 h t _x40 _x32 _x31 _x39 _x24 _x30 _x25 _x42 _x22 _x23 _x27)
  have h1 : ¬ p true 2 4 := fun t => c695 h _x27 _x24 _x38 _x40 t h0
  have h2 : ¬ p true 2 5 := fun t => c687 h _x27 _x24 _x37 _x40 t h0
  have h3 : ¬ p true 2 3 := fun t => c741 h _x27 _x26 _x40 _x37 t h0
  exact c1196 h _x22 _x30 _x31 _x32 _x23 h3 h1 h2
theorem c6692 (_x20 : p false 4 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c587 h _x27 _x25 t _x29 _x38 _x42
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 3 6 := fun t => c176 h h3 h2 h1 _x20 t _x12
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c6688 h t _x20 _x24 _x25 _x42 _x26 h2 _x12 _x23 _x38 _x27 _x29
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c6689 h t h7 _x20 _x25 h2 _x12 h3 _x38 _x27 _x29
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c597 h _x26 _x25 h9 _x29 t _x42
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p true 4 5 := fun t => c6691 h t h10 h9 h6 h5 _x24 h0 _x25 _x42 _x26 _x22 _x23 _x38 _x27
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c424 h h3 h2 h11 _x20 h13 t
  have h15 : ¬ p false 2 6 := fun t => c412 h h3 h2 h7 h13 _x20 t
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  exact c719 h _x27 _x25 h9 _x38 h16 h17
theorem c6693 (_x36 : p true 2 6) (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c737 h _x27 _x26 _x38 _x37 t _x36
  have h1 : ¬ p true 2 5 := fun t => c719 h _x27 _x25 _x37 _x38 t _x36
  have h2 : ¬ p true 2 3 := fun t => c717 h _x26 _x25 _x37 t _x36 _x42
  exact c1196 h _x22 _x30 _x31 _x32 _x23 h2 h0 h1
theorem c6694 (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1194 h _x22 _x30 _x31 _x32 _x23 t _x35 _x36)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1193 h _x22 _x30 _x31 _x32 _x23 t _x35 _x36)
  exact c735 h _x27 _x26 _x38 h0 h1 _x41
theorem c6695 (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c6693 h t _x37 _x32 _x31 _x30 _x25 _x42 _x26 _x22 _x23 _x38 _x27
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c6694 h t h0 _x32 _x31 _x41 _x30 _x26 _x22 _x23 _x38 _x27)
  have h2 : ¬ p true 2 4 := fun t => c683 h _x27 _x24 _x37 t h1 _x42
  have h3 : ¬ p true 2 3 := fun t => c731 h _x27 _x26 h1 t _x37 _x41
  exact c1195 h _x22 _x30 _x31 _x32 _x23 h3 h2 h0
theorem c6696 (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x16 : p false 3 4) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 3 6 := fun t => c6690 h _x36 _x40 _x32 _x31 t _x24 _x30 _x25 _x42 _x22 _x23 _x27
  have h5 : ¬ p false 3 6 := fun t => c172 h h2 h1 h0 _x16 t h3
  exact c18 h h5 h4
theorem c6697 (_x24 : p true 0 3) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c587 h _x27 _x25 t _x29 _x38 _x42
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p false 4 6 := fun t => c6692 h t _x24 _x25 _x42 _x26 _x22 _x12 _x23 _x38 _x27 _x29
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c557 h _x25 _x24 _x29 t _x42 h4
  have h6 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 h4 t _x29 _x38
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h8 : ¬ p true 3 4 := fun t => c6695 h t h6 h5 h4 _x24 h0 _x25 _x42 _x26 _x22 _x23 _x38 _x27
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c68 h h2 h1 h7 t h9 _x12
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c6696 h t h11 h9 h6 h5 _x24 h0 _x25 _x42 _x22 _x23 _x27)
  have h13 : ¬ p true 2 4 := fun t => c695 h _x27 _x24 _x38 h11 t h12
  have h14 : ¬ p true 2 3 := fun t => c725 h _x27 _x25 h11 _x38 t h12
  have h15 : ¬ p true 2 5 := fun t => c693 h _x25 _x24 _x38 t h12 h4
  exact c1196 h _x22 h0 h5 h6 _x23 h14 h13 h15
theorem c6698 (_x16 : p false 3 4) (_x10 : p false 1 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c68 h _x2 _x1 _x10 t _x16 _x12
  have h1 : ¬ p false 4 6 := fun t => c6689 h _x16 _x10 t _x25 _x1 _x12 _x2 _x38 _x27 _x29
  have h2 : ¬ p false 2 5 := fun t => c100 h _x3 _x2 t _x10 _x9 _x16
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c4960 h _x38 h1 h2 t _x3 _x2 _x1)
  have h5 : ¬ p true 1 6 := fun t => c605 h _x27 _x25 h3 _x38 _x29 t
  have h6 : ¬ p false 1 6 := fun t => c220 h _x3 _x2 h4 t _x9 _x16
  exact c11 h h6 h5
theorem c6699 (_x31 : ¬ p true 1 5) (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p true 0 3 := fun t => c6697 h t h3 h2 h1 _x22 _x12 _x23 h0 _x27 _x29
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p true 1 4 := fun t => c587 h _x27 h3 t _x29 h0 h2
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h11 : ¬ p false 3 4 := fun t => c6698 h t h10 h5 h7 h3 h8 _x12 h9 h0 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c597 h h1 h3 h12 _x29 t h2
  have h14 : ¬ p true 2 6 := fun t => c6693 h t h12 h13 _x31 h6 h3 h2 h1 _x22 _x23 h0 _x27
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : ¬ p false 4 6 := fun t => c174 h h5 h8 h7 t h16 _x12
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c6694 h t h14 h13 _x31 h18 h6 h1 _x22 _x23 h0 _x27)
  have h20 : ¬ p true 2 3 := fun t => c731 h _x27 h1 h19 t h12 h18
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c1195 h _x22 h6 _x31 h13 _x23 h20 t h14)
  have h22 : ¬ p true 3 6 := fun t => c733 h _x27 h1 h19 h21 h12 t
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h24 : ¬ p false 2 5 := fun t => c288 h h5 h8 h10 t h16 h23
  have h25 : ¬ p false 2 4 := fun t => c212 h h5 h9 t h7 h15 h23
  exact c1768 h _x4 h25 h11 h17 _x5 h24 _x17 _x21
theorem c6700 (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 4 6 := fun t => c188 h _x2 h3 h4 t h0 _x12
  have h6 : ¬ p false 2 6 := fun t => c220 h h1 _x2 t h4 h2 h0
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 h7 t _x29 _x31
  have h10 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 h7 h8 t _x31
  have h11 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 _x31 _x29 t h8
  exact c1255 h _x22 h10 _x30 _x32 _x24 h11 _x37 h9
theorem c6701 (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : ¬ p false 0 4 := fun t => c6687 h t _x21 _x17 _x6 _x29
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c587 h h8 h11 t _x29 h7 h9
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p true 0 3 := fun t => c6697 h t h11 h9 h1 h2 h4 h5 h7 h8 _x29
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c6699 h t h10 _x21 h0 h2 h4 h5 _x17 h8 _x29)
  have h17 : ¬ p true 3 4 := fun t => c595 h h8 h11 t _x29 h16 h9
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c6698 h h18 t h15 h13 h11 h3 h4 h6 h7 h8 _x29
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c6700 h t h17 h16 h14 h12 h11 h1 h2 h4 h6 h8 _x29)
  have h21 : ¬ p true 4 5 := fun t => c605 h h8 h11 t h7 _x29 h20
  have h22 : ¬ p true 4 6 := fun t => c607 h h1 h11 t h20 _x29 h7
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h25 : ¬ p false 2 5 := fun t => c54 h h15 h3 h13 h23 t h4
  have h26 : ¬ p false 3 6 := fun t => c176 h h6 h3 h13 h24 t h4
  have h27 : ¬ p false 2 6 := fun t => c174 h h15 h3 h13 h24 t h4
  have h28 : ¬ p false 1 6 := fun t => c188 h h6 h3 t h24 h18 h4
  exact c1886 h h0 h19 h25 _x17 _x6 h28 h27 h26
theorem c6702 (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c400 h _x2 _x1 _x9 _x19 _x21 t
  have h1 : ¬ p false 2 5 := fun t => c404 h _x2 _x1 _x9 _x20 _x21 t
  have h2 : ¬ p false 3 6 := fun t => c176 h _x2 _x1 _x9 _x20 t _x12
  exact c1886 h _x5 _x10 h1 _x17 _x6 _x11 h0 h2
theorem c6703 (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c640 h t _x2 _x13 _x19 _x21 _x18
  have h1 : ¬ p false 1 3 := fun t => c164 h _x2 _x1 t _x18 _x20 _x13
  exact c862 h h0 _x4 _x5 _x6 h1 _x9 _x10 _x11
theorem c6704 (_x25 : p true 0 4) (_x32 : p true 1 6) (_x16 : p false 3 4) (_x31 : p true 1 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c6701 h t _x17 _x6 _x29)
  have h1 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p true 4 5 := fun t => c605 h h9 _x25 t h8 _x29 _x32
  have h11 : ¬ p true 4 6 := fun t => c607 h h2 _x25 t _x32 _x29 h8
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : ¬ p false 1 5 := fun t => c68 h h7 h4 t h12 _x16 h5
  have h15 : ¬ p false 1 6 := fun t => c188 h h7 h4 t h13 _x16 h5
  have h16 : ¬ p false 1 4 := fun t => c6702 h t h15 h14 h13 h12 h0 h1 h4 h5 h7 _x17 _x6
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c593 h h2 _x25 h17 _x32 t h8
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 0 4 := fun t => c632 h t h7 h5 h19 h0 h12
  have h21 : ¬ p false 2 4 := fun t => c6703 h t h20 h19 h16 h15 h14 h13 h12 h0 h1 h4 h7 _x6
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : ¬ p true 2 5 := fun t => c479 h h9 _x25 h22 t _x31 _x32
  have h24 : ¬ p true 2 6 := fun t => c481 h h2 _x25 h22 t _x32 _x31
  have h25 : ¬ p true 1 2 := fun t => c135 h h2 _x25 h22 t _x29 h8
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h24)
  have h28 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h25)
  exact c5631 h h19 h0 h13 h26 h20 _x16 h12 h27 h28 h5
theorem c6705 (_x30 : p true 1 4) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 0 3 := fun t => c4881 h h1 t _x1 h0
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c575 h _x27 h3 _x38 t _x30 _x32
  have h5 : ¬ p true 4 6 := fun t => c615 h _x27 _x26 _x38 _x29 _x30 t
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h7 : ¬ p true 2 6 := fun t => c6685 h t _x37 _x25 h4 h5 _x31 h3 _x26 _x23 _x38 _x27 _x29
  have h8 : ¬ p false 3 6 := fun t => c632 h h1 h0 _x12 t _x21 h6
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : ¬ p false 1 2 := fun t => c392 h h1 _x1 t h9 _x21 h6
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c365 h _x27 h3 _x38 t h12 _x32
  have h14 : ¬ p true 2 3 := fun t => c371 h _x27 _x26 _x31 h12 t h10
  exact c1493 h _x23 h14 h13 h7 _x25 _x37 h4 h5
theorem c6706 (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c365 h _x27 _x24 _x38 _x35 t _x32
  have h1 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t _x35
  have h2 : ¬ p true 2 3 := fun t => c377 h _x27 _x26 _x35 t _x29 _x32
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c1506 h _x23 h0 h2 h1 _x25 _x30 _x37 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c1505 h _x23 h0 h2 h1 _x25 _x30 _x37 t)
  exact c555 h _x27 _x24 _x29 _x31 h3 h4
theorem c6707 (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c6701 h t _x17 _x6 _x29)
  have h2 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p true 0 4 := fun t => c6704 h t _x32 h0 _x31 _x17 _x6 _x29
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c4881 h h12 t h5 h8
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c6705 h t h11 _x32 _x37 _x31 h1 h3 h5 h6 h7 h9 h10 _x29
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p true 2 5 := fun t => c6706 h t h15 h14 h11 _x32 _x37 _x31 h3 h7 h9 h10 _x29
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c654 h h12 h8 h18 h1 t h0
  have h20 : ¬ p false 1 6 := fun t => c456 h h12 h8 h18 h1 t h16
  have h21 : ¬ p false 4 6 := fun t => c404 h h8 h5 h16 t h1 h18
  have h22 : ¬ p false 1 5 := fun t => c58 h h12 h5 t h18 h6 h0
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c1874 h h2 h22 _x17 t _x6 h20 h19 h21)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h25 : ¬ p false 2 6 := fun t => c400 h h8 h5 h16 h23 h1 t
  have h26 : ¬ p true 4 5 := fun t => c555 h h10 h14 _x29 _x31 t h24
  have h27 : p true 2 6 := Classical.byContradiction (fun t => c15 h h25 t)
  exact c6672 h h27 h11 _x37 h15 h26 _x31 h14 h3 h7 h9 h10 _x29
theorem c6708 (_x19 : p false 4 5) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c834 h _x11 _x9 _x16 _x12 t _x21
  have h1 : ¬ p false 4 6 := fun t => c188 h _x2 _x1 _x11 t _x16 _x12
  have h2 : ¬ p false 1 5 := fun t => c68 h _x2 _x1 t _x19 _x16 _x12
  have h3 : ¬ p false 2 6 := fun t => c400 h _x2 _x1 _x9 _x19 _x21 t
  have h4 : ¬ p false 1 2 := fun t => c742 h _x11 t _x12 _x16 _x19 _x21
  have h5 : ¬ p false 0 3 := fun t => c548 h t _x1 _x11 _x21 _x19 _x16
  have h6 : ¬ p false 2 4 := fun t => c428 h _x2 _x1 _x11 _x21 _x19 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c1883 h _x5 h2 h0 _x17 _x6 h3 t h1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c913 h h5 t _x5 _x6 h4 h6 h0 h3)
  exact c632 h h8 _x2 _x12 h7 _x21 _x19
theorem c6709 (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c6701 h t _x17 _x6 _x29)
  have h1 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p true 1 6 := fun t => c6707 h t _x37 _x31 _x17 _x6 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c188 h h7 h4 h12 t h10 h5
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c615 h h9 h2 h8 _x29 t h14
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c834 h h12 h16 h10 h5 t h0
  have h18 : ¬ p false 4 5 := fun t => c6708 h t h16 h12 h10 h0 h1 h4 h5 h7 _x17 _x6
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c555 h h9 t _x29 _x31 h19 h14
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 2 6 := fun t => c220 h h21 h7 t h12 h16 h10
  exact c4960 h h8 h13 h17 h22 h21 h7 h4
theorem c6710 (_x16 : p false 3 4) (_x31 : p true 1 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c6709 h t _x31 _x17 _x6 _x29)
  have h4 : ¬ p true 4 6 := fun t => c611 h h2 h1 _x31 _x29 h3 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c6701 h t _x17 _x6 _x29)
  have h7 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h10 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p false 1 6 := fun t => c188 h h11 h8 t h5 _x16 h9
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c621 h h2 h1 t h3 _x29 h14
  have h16 : ¬ p true 1 4 := fun t => c617 h h2 h1 h12 h3 t h14
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : ¬ p false 1 5 := fun t => c68 h h11 h8 t h17 _x16 h9
  exact c6702 h h18 h13 h19 h5 h17 h6 h0 h8 h9 h11 _x17 _x6
theorem c6711 (_x9 : p false 1 4) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 4 6 := fun t => c611 h _x27 h0 _x31 _x29 _x37 t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 2 5 := fun t => c404 h _x2 _x1 _x9 h2 _x21 t
  have h4 : ¬ p false 3 6 := fun t => c176 h _x2 _x1 _x9 h2 t _x12
  have h5 : ¬ p false 2 6 := fun t => c400 h _x2 _x1 _x9 _x19 _x21 t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h9 : ¬ p true 2 4 := fun t => c733 h _x27 h0 h6 t _x37 h7
  have h10 : ¬ p true 1 2 := fun t => c375 h _x27 h0 h6 t _x29 h7
  have h11 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 _x31 h6 h8
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h15 : ¬ p false 1 6 := fun t => c186 h h14 _x1 t h2 h12 _x12
  have h16 : ¬ p false 1 5 := fun t => c66 h h14 _x1 t _x19 h12 _x12
  exact c4579 h h5 _x17 h16 h15 h4 h1 h13 h3 _x29 h9 _x37 _x5 h14
theorem c6712 (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 4 6 := fun t => c611 h _x27 h0 _x31 _x29 _x37 t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 1 4 := fun t => c6711 h t _x19 _x37 _x31 _x21 _x5 _x1 _x12 _x2 _x17 _x27 _x29
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c617 h _x27 h0 h3 _x37 h5 t
  have h7 : ¬ p true 3 6 := fun t => c613 h _x27 h0 _x31 h5 _x37 t
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : ¬ p false 2 5 := fun t => c424 h _x2 _x1 h8 h2 _x19 t
  have h11 : ¬ p false 2 4 := fun t => c428 h _x2 _x1 h8 _x21 _x19 t
  have h12 : ¬ p false 1 5 := fun t => c296 h _x2 _x1 t _x21 h9 _x12
  have h13 : ¬ p false 0 4 := fun t => c632 h t _x2 _x12 h9 _x21 _x19
  exact c1786 h h13 h4 h11 _x16 _x5 h12 h10 _x17
theorem c6713 (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x30 : p true 1 4) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c1786 h t _x9 _x13 _x16 _x5 _x10 _x14 _x17)
  have h4 : ¬ p true 0 3 := fun t => c111 h h1 t _x29 _x30 h2 h0
  have h5 : ¬ p false 0 3 := fun t => c4881 h h3 t _x1 _x2
  exact c3 h h5 h4
theorem c6714 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x16 : ¬ p false 3 4) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x5 : ¬ p false 0 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 1 4 := fun t => c176 h h2 h0 t h1 h3 _x12
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c6713 h t _x14 h4 _x10 _x30 _x16 _x5 h0 h2 _x17 _x29)
  have h10 : ¬ p false 0 3 := fun t => c186 h t h0 h5 h1 h9 _x12
  have h11 : ¬ p false 0 4 := fun t => c182 h t h0 h5 h3 _x12 h9
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : ¬ p true 5 6 := fun t => c6697 h h12 h13 t h6 _x22 _x12 _x23 h7 _x27 _x29
  have h15 : ¬ p true 1 2 := fun t => c109 h h13 h12 _x29 t h8 _x40
  have h16 : ¬ p true 2 4 := fun t => c111 h h6 h12 _x29 _x30 t h8
  have h17 : ¬ p true 2 3 := fun t => c121 h h13 h12 t h8 _x31 _x30
  exact c1607 h _x23 h15 h17 h16 _x32 _x39 _x41 h14
theorem c6715 (_x35 : p true 2 5) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c109 h _x25 _x24 _x29 t _x35 _x40
  have h1 : ¬ p true 2 4 := fun t => c111 h _x26 _x24 _x29 _x30 t _x35
  have h2 : ¬ p true 2 3 := fun t => c121 h _x25 _x24 t _x35 _x31 _x30
  exact c1607 h _x23 h0 h2 h1 _x32 _x39 _x41 _x42
theorem c6716 (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c1597 h _x23 t _x34 _x35 _x32 _x39 _x41 _x42)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1592 h _x23 t _x34 _x35 _x32 _x39 _x41 _x42)
  exact c117 h _x25 _x24 h1 h0 _x31 _x40
theorem c6717 (_x13 : p false 2 4) (_x42 : ¬ p true 5 6) (_x14 : p false 2 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 0 3 := fun t => c306 h t _x1 h0 _x21 _x14 _x12
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p false 0 4 := fun t => c182 h t _x1 h0 h3 _x12 _x13
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c6715 h t h7 _x42 h2 _x39 _x30 _x32 _x40 _x41 _x31 _x26 _x23 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c6716 h t h8 h7 _x42 h2 _x39 _x32 _x40 _x41 _x31 _x23)
  have h10 : ¬ p true 2 3 := fun t => c6178 h _x13 h2 h0 _x21 h9 h4 _x30 _x1 _x14 t h5
  have h11 : ¬ p true 1 2 := fun t => c127 h h7 h2 _x38 _x31 t h9
  exact c1602 h _x23 h11 h10 h8 _x32 _x39 _x41 _x42
theorem c6718 (_x30 : p true 1 4) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : ¬ p false 4 5 := fun t => c6712 h t _x16 _x37 _x31 _x21 _x5 h2 _x12 h1 _x17 _x27 _x29
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c621 h _x27 h0 h4 _x37 _x29 t
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c611 h _x27 h0 _x31 _x29 _x37 t
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 3 6 := fun t => c613 h _x27 h0 _x31 _x30 _x37 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c296 h h1 h2 t _x21 h10 _x12
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c6714 h t h11 h9 _x30 h5 h4 _x16 h7 _x31 _x5 _x22 _x12 _x23 _x17 _x27 _x29)
  have h13 : ¬ p false 0 3 := fun t => c306 h t h2 h6 _x21 h12 _x12
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c563 h _x27 h14 _x37 _x30 _x31 t
  have h16 : ¬ p false 2 4 := fun t => c6717 h t h15 h12 h9 _x30 h5 h4 h7 _x31 _x21 h0 h2 _x12 _x23 h8 _x29
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c111 h h0 h14 _x29 _x30 h17 t
  have h19 : ¬ p true 1 2 := fun t => c125 h h0 h14 _x37 h17 t _x31
  have h20 : ¬ p true 2 3 := fun t => c119 h h0 h14 t h17 _x30 _x31
  exact c1602 h _x23 h19 h20 h18 h5 h9 h7 h15
theorem c6719 (_x31 : p true 1 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c6701 h t _x17 _x6 _x29)
  have h1 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c6709 h t _x31 _x17 _x6 _x29)
  have h10 : ¬ p true 4 6 := fun t => c611 h h8 h2 _x31 _x29 h9 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c6710 h t _x31 _x17 _x6 _x29
  have h13 : ¬ p false 4 5 := fun t => c6712 h t h12 h9 _x31 h0 h1 h4 h5 h7 _x17 h8 _x29
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c621 h h8 h2 h14 h9 _x29 t
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p true 1 4 := fun t => c6718 h t h12 h9 _x31 h0 h1 h3 h5 h6 _x17 h8 _x29
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 2 5 := fun t => c404 h h7 h4 h18 h11 h0 t
  have h20 : ¬ p false 3 6 := fun t => c176 h h7 h4 h18 h11 t h5
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : ¬ p true 2 4 := fun t => c733 h h8 h2 h21 t h9 h22
  have h24 : ¬ p true 0 4 := fun t => c603 h h8 t h14 _x31 _x29 h22
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  have h26 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h24)
  have h27 : ¬ p false 0 3 := fun t => c186 h t h4 h16 h11 h25 h5
  have h28 : ¬ p false 1 3 := fun t => c4666 h h11 h5 h25 h19 t h26 h7 h4
  have h29 : ¬ p false 1 5 := fun t => c416 h h7 h4 t h0 h11 h25
  exact c1676 h h27 h28 h12 h20 h1 h29 h19 h13
theorem c6720 (_x37 : p true 3 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 2 3 := fun t => c731 h _x27 _x26 _x35 t _x37 _x41
  have h3 : ¬ p true 1 6 := fun t => c621 h _x27 _x26 _x40 _x37 _x29 t
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c1195 h _x22 _x30 _x31 h3 _x23 h2 _x34 t)
  have h5 : ¬ p true 0 3 := fun t => c687 h _x27 t _x37 _x40 _x35 h4
  have h6 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 _x35 h4
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  exact c4881 h h8 h7 h0 h1
theorem c6721 (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x35 : p true 2 5) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c6701 h t _x17 _x6 _x29)
  have h1 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c6719 h t _x17 _x6 _x29
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c296 h h5 h2 h7 h0 t h3
  have h9 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 4 5 := fun t => c68 h h5 h2 h7 t _x16 h3
  have h12 : ¬ p false 2 6 := fun t => c836 h h7 _x9 _x16 h3 t h0
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c1868 h h9 t _x17 h11 _x6 h12 h8 _x20)
  have h15 : ¬ p false 1 6 := fun t => c834 h t _x9 _x16 h3 h14 h0
  have h16 : ¬ p false 0 3 := fun t => c100 h t h5 h14 h7 _x9 _x16
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  exact c353 h h10 h18 _x29 h17 h13 _x35
theorem c6722 (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 1 5 := fun t => c6719 h t _x17 _x6 _x29
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c6701 h t _x17 _x6 _x29)
  have h4 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h9 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h14 : ¬ p false 4 6 := fun t => c416 h h10 h7 h2 h3 t h13
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p false 3 4 := fun t => c6721 h t h14 _x35 h0 _x17 _x6 _x29
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c6720 h h17 t h15 _x34 _x35 _x30 h1 h5 h6 h9 h11 h12 _x29
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c66 h t h7 h2 h19 h13 h8
  have h21 : ¬ p false 2 6 := fun t => c400 h h10 h7 h0 h19 h3 t
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  exact c689 h h5 h22 h17 h15 h23 _x35
theorem c6723 (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c6701 h t _x17 _x6 _x29)
  have h2 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c6719 h t _x17 _x6 _x29
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c296 h h6 h3 h8 h1 t h4
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h14 : ¬ p true 1 2 := fun t => c375 h h13 h12 _x35 t _x29 h10
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c6722 h t _x35 _x30 _x17 _x6 _x29)
  have h17 : ¬ p true 3 4 := fun t => c733 h h13 h12 _x35 h16 t h10
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c744 h h8 h15 h4 h18 t h1
  exact c6721 h h18 h19 _x35 h0 _x17 _x6 _x29
theorem c6724 (_x16 : p false 3 4) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c68 h _x2 _x1 _x10 t _x16 _x12
  have h1 : ¬ p false 1 6 := fun t => c834 h t _x9 _x16 _x12 _x14 _x21
  have h2 : ¬ p false 0 4 := fun t => c58 h t _x1 _x10 _x14 _x12 _x16
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  exact c605 h _x27 h5 h3 _x38 _x29 h4
theorem c6725 (_x40 : p true 4 5) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c621 h _x27 _x26 _x40 _x37 _x29 t
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c6694 h _x35 t h0 _x31 _x41 _x30 _x26 _x22 _x23 _x38 _x27)
  have h2 : ¬ p true 2 3 := fun t => c741 h _x27 _x26 _x40 _x37 t h1
  have h3 : ¬ p true 2 4 := fun t => c737 h _x27 _x26 _x38 _x37 t h1
  exact c1196 h _x22 _x30 _x31 h0 _x23 h2 h3 _x35
theorem c6726 (_x30 : ¬ p true 1 4) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c6701 h t _x17 _x6 _x29)
  have h1 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c6719 h t _x17 _x6 _x29
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c296 h h5 h2 h7 h0 t h3
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h15 : ¬ p true 2 5 := fun t => c6723 h t _x30 _x17 _x6 _x29
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c404 h h5 h2 h14 t h0 h16
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p false 3 4 := fun t => c6724 h t h16 h14 h7 h0 h2 h3 h5 h12 h13 _x29
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p true 4 5 := fun t => c6725 h t h20 h18 h15 _x30 h6 h11 h1 h4 h12 h13 _x29
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h23 : ¬ p false 2 6 := fun t => c400 h h5 h2 h14 h22 h0 t
  have h24 : ¬ p false 0 3 := fun t => c54 h t h2 h14 h22 h16 h3
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h26 : ¬ p true 1 2 := fun t => c379 h h13 h11 h12 _x29 t h25
  have h27 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h26)
  have h28 : ¬ p false 1 6 := fun t => c6094 h h22 h27 h25 t h0 h11 h9 h2 h5 h12
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c11 h h28 t)
  have h30 : p false 1 3 := Classical.byContradiction (fun t => c1726 h h24 t h19 _x17 _x6 h28 h23 h17)
  have h31 : ¬ p true 0 4 := fun t => c607 h h11 t h18 h29 _x29 h12
  have h32 : ¬ p false 0 4 := fun t => c36 h t h2 h30 h3 h16 h22
  exact c4 h h32 h31
theorem c6727 (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c6663 h t _x17 _x6 _x29
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c6701 h t _x17 _x6 _x29)
  have h10 : ¬ p true 1 5 := fun t => c6719 h t _x17 _x6 _x29
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c296 h h3 h6 h11 h9 t h4
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c6726 h t _x17 _x6 _x29)
  have h15 : ¬ p true 4 6 := fun t => c615 h h0 h8 h1 _x29 h14 t
  have h16 : ¬ p true 4 5 := fun t => c619 h h0 h8 t h14 _x29 h13
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : ¬ p false 2 4 := fun t => c416 h h3 h6 h11 h9 h17 t
  have h20 : ¬ p false 2 6 := fun t => c412 h h3 h6 h11 h18 h17 t
  have h21 : ¬ p false 3 4 := fun t => c68 h h3 h6 h11 h18 t h4
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  exact c737 h h0 h8 h1 h24 h22 h23
theorem c6728 (_x26 : p true 0 5) (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x2 : p false 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p true 4 6 := fun t => c615 h _x27 _x26 _x38 _x29 _x30 t
  have h3 : ¬ p true 1 6 := fun t => c617 h _x27 _x26 _x38 _x37 _x30 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : ¬ p false 2 6 := fun t => c412 h _x2 h0 h1 _x19 h4 t
  have h7 : ¬ p false 2 5 := fun t => c424 h _x2 h0 h5 h4 _x19 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h10 : ¬ p true 1 2 := fun t => c379 h _x27 _x26 _x38 _x29 t h8
  have h11 : ¬ p true 2 4 := fun t => c737 h _x27 _x26 _x38 _x37 t h8
  have h12 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 h9 h8
  exact c1299 h _x22 h10 _x31 h3 h12 h11 _x40 h2
theorem c6729 (_x13 : p false 2 4) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c412 h _x2 _x1 _x10 _x19 _x20 t
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 1 6 := fun t => c448 h _x5 _x2 _x13 _x20 t _x10
  have h5 : ¬ p false 5 6 := fun t => c416 h _x2 _x1 _x10 t _x20 _x13
  have h6 : ¬ p false 1 3 := fun t => c44 h _x2 _x1 t h2 _x19 _x13
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h8 : ¬ p true 0 4 := fun t => c587 h h3 t _x30 _x29 _x38 h7
  have h9 : ¬ p true 1 2 := fun t => c787 h _x30 t h1 h7 _x38 _x37
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h12 : ¬ p false 0 3 := fun t => c4881 h h10 t _x1 _x2
  have h13 : ¬ p false 2 3 := fun t => c24 h h10 _x1 h11 t h2 _x19
  exact c1735 h h12 h6 h13 _x16 _x6 h4 h0 h5
theorem c6730 (_x20 : p false 4 6) (_x5 : p false 0 5) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 2 6 := fun t => c412 h _x2 _x1 _x10 _x19 _x20 t
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p false 2 4 := fun t => c6729 h t _x20 _x5 _x38 _x1 _x2 _x10 _x19 _x16 _x37 _x30 _x6 _x29
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c231 h h1 t _x29 _x30 h5 h3
  have h7 : ¬ p true 5 6 := fun t => c817 h _x30 _x29 _x38 t h3 h5
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : ¬ p false 0 4 := fun t => c4881 h t h8 _x1 _x2
  have h11 : ¬ p false 3 6 := fun t => c532 h h8 _x1 _x10 _x19 _x20 t
  have h12 : ¬ p false 1 6 := fun t => c544 h h8 _x1 t _x20 _x19 h0
  have h13 : ¬ p false 1 4 := fun t => c524 h h8 _x1 t _x20 h9 h0
  exact c1836 h h10 h13 h4 _x16 _x6 h12 h2 h11
theorem c6731 (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 0 3 := fun t => c231 h h4 t _x29 _x30 _x34 _x36
  have h6 : ¬ p true 5 6 := fun t => c817 h _x30 _x29 _x38 t _x36 _x34
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c1109 h _x22 _x23 h5 t _x31 _x35 _x40 h6)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h10 : ¬ p false 0 4 := fun t => c4881 h t h7 h0 h1
  have h11 : ¬ p true 2 3 := fun t => c253 h h4 h8 _x30 _x29 t _x36
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c56 h h1 h0 t _x19 h3 h12
  have h14 : ¬ p false 1 6 := fun t => c308 h h1 h0 t h9 h3 h12
  have h15 : ¬ p false 2 4 := fun t => c66 h h7 h0 h2 _x19 t h12
  have h16 : ¬ p false 3 6 := fun t => c296 h h1 h0 h2 h9 t h12
  exact c1836 h h10 h13 h15 _x16 _x6 h14 _x15 h16
theorem c6732 (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x26 : ¬ p true 0 5) (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c587 h _x27 _x25 _x30 _x29 _x38 t
  have h1 : ¬ p true 2 3 := fun t => c253 h _x27 _x25 _x30 _x29 t _x36
  have h2 : ¬ p true 1 2 := fun t => c259 h _x27 _x25 _x37 _x29 t _x36
  exact c1559 h _x23 h2 h1 _x34 _x26 _x31 _x40 h0
theorem c6733 (_x15 : ¬ p false 2 6) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 0 5 := fun t => c6728 h t _x38 _x22 _x40 h1 _x31 _x19 _x37 _x30 h3 _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c6730 h t h5 _x38 h2 h1 h0 _x19 _x16 _x37 _x30 _x6 _x29
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c813 h _x30 _x29 _x38 t _x36 h7
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h10 : ¬ p true 2 4 := fun t => c6731 h t _x15 h8 _x36 _x38 _x22 _x40 _x23 _x31 _x19 _x16 _x30 _x6 _x29
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c44 h h1 h2 t h9 _x19 h11
  have h13 : ¬ p true 0 4 := fun t => c6732 h t h10 _x36 h4 _x38 _x40 _x23 _x31 _x37 _x30 h3 _x29
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c4881 h h14 t h2 h1
  have h16 : ¬ p false 2 3 := fun t => c62 h h14 h2 h0 h9 t h11
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1736 h h15 h12 h16 _x16 _x6 t _x15 h6)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c1733 h h15 h12 h16 _x16 _x6 _x15 h6 t)
  exact c6203 h h18 h14 h17 h7 h19 _x19 h2 h1 h3 _x29
theorem c6734 (_x34 : ¬ p true 2 4) (_x15 : p false 2 6) (_x36 : p true 2 6) (_x26 : ¬ p true 0 5) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p false 4 6 := fun t => c6730 h t h2 _x38 _x1 h1 h0 _x19 _x16 _x37 _x30 _x6 _x29
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 0 4 := fun t => c6732 h t _x34 _x36 _x26 _x38 _x40 _x23 _x31 _x37 _x30 h5 _x29
  have h8 : ¬ p false 1 6 := fun t => c418 h h2 _x1 t _x15 h6 _x19
  have h9 : ¬ p false 1 3 := fun t => c44 h h1 _x1 t h4 _x19 h6
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h11 : ¬ p false 0 3 := fun t => c4881 h h10 t _x1 h1
  have h12 : ¬ p false 5 6 := fun t => c414 h h10 _x1 h0 t _x15 h6
  have h13 : ¬ p false 2 3 := fun t => c62 h h10 _x1 h0 h4 t h6
  exact c1734 h h11 h9 h13 _x16 _x6 h8 h3 h12
theorem c6735 (_x36 : p true 2 6) (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 0 5 := fun t => c6728 h t _x38 _x22 _x40 h1 _x31 _x19 _x37 _x30 h3 _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c6730 h t h5 _x38 h2 h1 h0 _x19 _x16 _x37 _x30 _x6 _x29
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h9 : ¬ p true 2 5 := fun t => c813 h _x30 _x29 _x38 t _x36 h7
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c6733 h t _x36 _x38 _x22 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29)
  have h11 : ¬ p false 3 6 := fun t => c292 h h1 h2 h0 h8 t h10
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c6734 h t h10 _x36 h4 _x38 h2 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29)
  have h14 : ¬ p true 0 3 := fun t => c231 h h3 t _x29 _x30 h13 _x36
  have h15 : ¬ p true 5 6 := fun t => c817 h _x30 _x29 _x38 t _x36 h13
  have h16 : ¬ p true 1 2 := fun t => c3833 h _x23 _x22 h14 h13 _x40 _x31 h12 _x29 h15 h9 t
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  exact c272 h h17 h2 h19 h10 h18 h8
theorem c6736 (_x3 : p false 0 3) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h3 : ¬ p false 1 2 := fun t => c272 h _x3 _x1 t _x15 _x21 h0
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  exact c255 h h1 h4 _x34 h5 _x29 _x39
theorem c6737 (_x21 : p false 5 6) (_x34 : p true 2 4) (_x36 : ¬ p true 2 6) (_x20 : ¬ p false 4 6) (_x26 : ¬ p true 0 5) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 3 6 := fun t => c292 h h0 _x1 h2 h1 t h3
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p false 1 4 := fun t => c400 h h0 _x1 t _x19 _x21 h3
  have h9 : ¬ p false 1 3 := fun t => c280 h h0 _x1 t h1 _x21 h3
  have h10 : ¬ p false 0 3 := fun t => c6736 h t _x21 _x34 h5 h3 _x1 h0 _x6 _x29
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c227 h h7 h11 _x29 t _x34 h6
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c392 h t _x1 h13 h3 _x21 _x19
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c587 h h7 h15 _x30 _x29 _x38 t
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c1554 h _x23 h12 t _x36 _x26 _x31 _x40 h16)
  have h18 : ¬ p true 1 6 := fun t => c239 h h7 h11 h17 _x34 _x30 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c308 h h0 _x1 h19 _x21 h1 t
  have h21 : ¬ p false 2 4 := fun t => c428 h h0 _x1 h19 _x21 _x19 t
  exact c1630 h h10 h9 h20 h4 h14 h8 h21 _x20
theorem c6738 (_x34 : p true 2 4) (_x36 : ¬ p true 2 6) (_x20 : ¬ p false 4 6) (_x26 : ¬ p true 0 5) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 3 6 := fun t => c292 h h0 _x1 h2 h1 t h3
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p false 5 6 := fun t => c6737 h t _x34 _x36 _x20 _x26 _x38 _x1 _x40 _x23 _x31 _x19 _x30 _x6 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c587 h h7 t _x30 _x29 _x38 h9
  have h11 : ¬ p true 2 5 := fun t => c825 h _x30 _x29 h5 h9 t _x34
  have h12 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 h6 h9 _x38
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h16 : ¬ p false 1 3 := fun t => c72 h h13 h0 h15 t h1 _x19
  have h17 : ¬ p false 0 3 := fun t => c4881 h h13 t _x1 h0
  have h18 : ¬ p false 1 6 := fun t => c420 h h13 _x1 t h3 h14 _x19
  have h19 : ¬ p false 2 3 := fun t => c24 h h13 _x1 h15 t h1 _x19
  exact c1734 h h17 h16 h19 _x16 _x6 h18 _x20 h8
theorem c6739 (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p true 0 4 := fun t => c587 h h1 t _x30 _x29 _x38 h2
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c4881 h h4 t _x1 _x2
  have h6 : ¬ p false 2 3 := fun t => c62 h h4 _x1 _x10 h0 t _x13
  exact c1734 h h5 _x8 h6 _x16 _x6 _x11 _x20 _x21
theorem c6740 (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 0 5 := fun t => c6728 h t _x38 _x22 _x40 h1 _x31 _x19 _x37 _x30 h4 _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c6730 h t h6 _x38 h0 h1 h2 _x19 _x16 _x37 _x30 _x6 _x29
  have h8 : ¬ p true 2 6 := fun t => c6735 h t _x38 _x22 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c292 h h1 h0 h2 h3 t h9
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c6738 h t h8 h7 h5 _x38 h0 _x40 _x23 _x31 _x19 _x16 _x30 _x6 _x29
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c418 h h6 h0 t h9 h13 _x19
  have h15 : ¬ p false 1 3 := fun t => c44 h h1 h0 t h3 _x19 h13
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c6739 h t h15 h14 h13 h7 _x38 h0 h1 h2 _x16 _x30 _x6 _x29)
  have h17 : ¬ p false 0 4 := fun t => c414 h t h0 h2 h16 h9 h13
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c587 h h4 h18 _x30 _x29 _x38 t
  have h20 : ¬ p true 1 2 := fun t => c6594 h h18 h5 h12 h8 t h19 _x30 h11 _x40 _x23 _x38 h4
  exact c1549 h _x23 h20 h12 h8 h5 _x31 _x40 h19
theorem c6741 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x27 : p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c1547 h _x23 t _x34 _x36 _x31 _x38 _x40 _x42)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1542 h _x23 t _x34 _x36 _x31 _x38 _x40 _x42)
  exact c251 h _x27 _x25 _x30 h0 h1 _x39
theorem c6742 (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c6741 h t _x42 _x25 _x34 _x39 _x38 _x40 _x23 _x31 _x30 _x27)
  have h1 : ¬ p true 2 3 := fun t => c253 h _x27 _x25 _x30 _x29 t h0
  have h2 : ¬ p true 1 2 := fun t => c259 h _x27 _x25 _x37 _x29 t h0
  exact c1557 h _x23 h2 h1 _x34 _x31 _x38 _x40 _x42
theorem c6743 (_x36 : p true 2 6) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c253 h _x27 _x25 _x30 _x29 t _x36
  have h1 : ¬ p true 1 2 := fun t => c259 h _x27 _x25 _x37 _x29 t _x36
  exact c1561 h _x23 h1 h0 _x34 _x26 _x31 _x38 _x40
theorem c6744 (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c6742 h t _x25 _x34 _x39 _x38 _x40 _x23 _x31 _x37 _x30 _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c589 h t _x25 _x30 _x29 _x39 h0
  have h2 : ¬ p true 2 6 := fun t => c6743 h t h1 _x25 _x34 _x38 _x40 _x23 _x31 _x37 _x30 _x27 _x29
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c1551 h _x23 t _x34 h2 h1 _x31 _x38 _x40)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c1546 h _x23 t _x34 h2 h1 _x31 _x38 _x40)
  exact c251 h _x27 _x25 _x30 h3 h4 _x39
theorem c6745 (_x34 : ¬ p true 2 4) (_x15 : p false 2 6) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : ¬ p false 3 6 := fun t => c292 h h1 h0 h3 h2 t _x15
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 4 6 := fun t => c412 h h1 h0 h3 _x19 t _x15
  have h7 : ¬ p true 3 5 := fun t => c6740 h t _x22 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p false 1 3 := fun t => c44 h h1 h0 t h2 _x19 h9
  have h11 : ¬ p true 0 4 := fun t => c6744 h t _x34 _x29 h5 h7 _x40 _x23 _x31 _x37 _x30 h8
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c4881 h h12 t h0 h1
  have h14 : ¬ p false 5 6 := fun t => c414 h h12 h0 h3 t _x15 h9
  have h15 : ¬ p false 1 6 := fun t => c460 h h12 h1 _x15 t h3 _x19
  have h16 : ¬ p false 2 3 := fun t => c62 h h12 h0 h3 h2 t h9
  exact c1734 h h13 h10 h16 _x16 _x6 h15 h6 h14
theorem c6746 (_x4 : p false 0 4) (_x34 : p true 2 4) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 6 := fun t => c412 h _x2 _x1 _x10 _x19 t _x15
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h5 : ¬ p false 1 6 := fun t => c460 h _x4 _x2 _x15 t _x10 _x19
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : ¬ p true 1 2 := fun t => c227 h h3 h6 _x29 t _x34 h1
  have h9 : ¬ p true 2 3 := fun t => c239 h h3 h6 t _x34 _x30 h7
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  exact c24 h _x4 _x1 h10 h11 h2 _x19
theorem c6747 (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c1556 h _x23 _x28 _x33 _x36 t _x31 _x38 _x40)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1552 h _x23 _x28 _x33 _x36 _x31 _x38 _x40 t)
  exact c597 h h0 _x25 _x37 _x29 _x32 h1
theorem c6748 (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c6745 h t _x15 _x22 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 3 6 := fun t => c292 h h2 h1 h4 h3 t _x15
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p false 0 4 := fun t => c6746 h t h0 _x15 h1 h2 h4 _x19 _x30 _x6 _x29
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c255 h h7 h9 h0 t _x29 h6
  have h11 : ¬ p true 3 5 := fun t => c6740 h t _x22 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h13 : ¬ p true 2 3 := fun t => c257 h h7 h9 h0 t _x29 h12
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c56 h h2 h1 t _x19 h3 h14
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c6747 h t h13 h12 h10 h9 h11 _x40 _x23 _x31 _x37 _x29)
  have h17 : ¬ p true 0 3 := fun t => c231 h h7 t _x29 _x30 h0 h16
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c294 h h18 h1 h4 t _x15 h14
  have h20 : ¬ p false 2 4 := fun t => c66 h h18 h1 h4 _x19 t h14
  exact c1834 h h8 h15 h20 _x16 _x6 _x11 h5 h19
theorem c6749 (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c1556 h _x23 _x28 _x33 _x36 t _x31 _x38 _x40)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1552 h _x23 _x28 _x33 _x36 _x31 _x38 _x40 t)
  exact c589 h h0 _x25 _x30 _x29 _x39 h1
theorem c6750 (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x4 : ¬ p false 0 4) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c418 h _x5 _x1 _x11 _x15 t _x19
  have h1 : ¬ p false 1 4 := fun t => c458 h _x5 _x2 _x15 _x11 t _x19
  have h2 : ¬ p false 1 3 := fun t => c338 h _x5 _x2 _x15 _x11 t _x17
  have h3 : ¬ p false 2 3 := fun t => c298 h _x5 _x1 _x11 _x15 t _x17
  exact c1630 h _x3 h2 h3 _x18 _x4 h1 h0 _x20
theorem c6751 (_x15 : p false 2 6) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h4 : ¬ p false 4 6 := fun t => c412 h h1 h0 h2 _x19 t _x15
  have h5 : ¬ p false 3 6 := fun t => c292 h h1 h0 h2 h3 t _x15
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c6745 h t _x15 _x22 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29)
  have h8 : ¬ p false 0 4 := fun t => c6746 h t h7 _x15 h0 h1 h2 _x19 _x30 _x6 _x29
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c6748 h t _x15 _x22 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29)
  have h11 : ¬ p false 0 3 := fun t => c340 h t h1 _x15 h10 h2 h3
  have h12 : ¬ p false 0 5 := fun t => c6750 h t h11 h10 h8 h5 h4 _x15 h0 h1 _x19 h3
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c589 h h13 h9 _x30 _x29 h6 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c400 h h1 h0 t _x19 h15 _x15
  have h17 : ¬ p false 1 3 := fun t => c280 h h1 h0 t h3 h15 _x15
  have h18 : ¬ p false 2 4 := fun t => c428 h h1 h0 h10 h15 _x19 t
  have h19 : ¬ p false 2 3 := fun t => c308 h h1 h0 h10 h15 h3 t
  exact c1630 h h11 h17 h19 h5 h8 h16 h18 h4
theorem c6752 (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1836 h _x4 _x9 _x13 _x16 _x6 t _x15 _x18)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1833 h _x4 _x9 _x13 _x16 _x6 _x15 _x18 t)
  exact c320 h _x3 _x2 _x7 h0 h1 _x17
theorem c6753 (_x24 : ¬ p true 0 3) (_x15 : ¬ p false 2 6) (_x38 : ¬ p true 3 5) (_x22 : ¬ p true 0 1) (_x2 : p false 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : ¬ p false 0 4 := fun t => c4881 h t h5 h1 _x2
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c253 h h4 h7 _x30 _x29 t h0
  have h9 : ¬ p true 1 2 := fun t => c259 h h4 h7 _x37 _x29 t h0
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h12 : ¬ p false 1 4 := fun t => c56 h _x2 h1 t _x19 h3 h10
  have h13 : ¬ p false 2 4 := fun t => c66 h h5 h1 h2 _x19 t h10
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c6752 h t h13 h12 h11 h6 h5 _x15 _x2 _x16 h3 _x6)
  have h15 : ¬ p false 5 6 := fun t => c296 h _x2 h1 h2 t h14 h10
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c1835 h h6 h12 h13 _x16 _x6 t _x15 h15)
  have h18 : ¬ p false 0 5 := fun t => c328 h t _x2 h10 h14 h17 h2
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c597 h h19 h7 _x37 _x29 t h16
  have h21 : ¬ p true 3 6 := fun t => c589 h h19 h7 _x30 _x29 t h16
  exact c1249 h _x22 h9 _x31 h20 _x24 h8 _x38 h21
theorem c6754 (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 3 6 := fun t => c6744 h _x25 _x34 _x29 t _x38 _x40 _x23 _x31 _x37 _x30 h3
  have h5 : ¬ p true 2 3 := fun t => c253 h h3 _x25 _x30 _x29 t _x36
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c6743 h _x36 t _x25 _x34 _x38 _x40 _x23 _x31 _x37 _x30 h3 _x29)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c1557 h _x23 _x28 h5 _x34 _x31 _x38 _x40 t)
  have h9 : ¬ p true 1 6 := fun t => c597 h h6 _x25 _x37 _x29 t h8
  have h10 : ¬ p false 1 6 := fun t => c758 h t h0 h1 _x19 h2 h7
  exact c11 h h10 h9
theorem c6755 (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c758 h t _x7 _x13 _x19 _x17 _x18
  have h1 : ¬ p false 4 6 := fun t => c762 h _x10 _x7 _x13 t _x18 _x17
  exact c1736 h _x3 _x8 _x12 _x16 _x6 h0 _x15 h1
theorem c6756 (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c1736 h _x3 _x8 _x12 _x16 _x6 _x11 _x15 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1735 h _x3 _x8 _x12 _x16 _x6 _x11 _x15 t)
  exact c416 h _x2 _x1 _x10 h1 h0 _x13
theorem c6757 (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : ¬ p true 3 5 := fun t => c6740 h t _x22 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h6 : ¬ p false 2 6 := fun t => c6751 h t _x22 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c6753 h t h6 h5 _x22 h0 _x31 _x19 _x16 _x37 _x30 _x6 _x29)
  have h9 : ¬ p true 2 4 := fun t => c231 h h3 h8 _x29 _x30 t h7
  have h10 : ¬ p true 1 2 := fun t => c243 h h3 h8 _x37 _x30 t h7
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h13 : ¬ p false 1 3 := fun t => c44 h h0 h4 t h2 _x19 h11
  have h14 : ¬ p false 0 3 := fun t => c28 h t h4 h12 h11 _x19 h2
  have h15 : ¬ p true 0 4 := fun t => c6754 h t h10 h9 h7 h5 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c62 h h16 h4 h1 h2 t h11
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p false 3 6 := fun t => c6755 h t h17 h14 h13 h12 h11 h6 h1 _x19 _x16 h2 _x6
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c6756 h t h17 h14 h13 h11 h6 h4 h0 h1 _x16 _x6)
  have h21 : ¬ p false 5 6 := fun t => c428 h h0 h4 h20 t _x19 h11
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c1733 h h14 h13 h17 _x16 _x6 h6 t h21)
  have h23 : ¬ p false 0 5 := fun t => c438 h t h0 h12 h20 h22 _x19
  have h24 : ¬ p false 2 5 := fun t => c424 h h0 h4 h20 h22 _x19 t
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c4574 h h17 _x16 h0 h20 h19 t h12 h24 h13 h9 _x37 h23 h16)
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c14 h h24 t)
  exact c731 h h3 h25 h27 h18 _x37 h26
theorem c6758 (_x11 : p false 1 6) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 2 6 := fun t => c460 h _x4 h0 t _x11 h1 _x19
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c171 h h3 _x22 _x30 _x37 t h5
  have h7 : ¬ p true 2 4 := fun t => c159 h h3 _x22 _x29 _x37 t h5
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : ¬ p false 1 4 := fun t => c88 h _x4 h0 h8 h2 h1 t
  have h11 : ¬ p false 1 3 := fun t => c84 h _x4 h0 h8 t h1 _x19
  have h12 : ¬ p false 4 6 := fun t => c854 h _x11 h1 h2 h8 h9 t
  have h13 : ¬ p false 3 6 := fun t => c858 h _x11 h1 _x19 h9 h8 t
  have h14 : ¬ p false 0 1 := fun t => c62 h _x4 t h1 h2 h8 h9
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c1386 h h14 t h11 h10 _x6 h4 h13 h12)
  have h17 : ¬ p false 5 6 := fun t => c440 h _x4 h0 h16 _x11 t _x19
  have h18 : ¬ p false 0 3 := fun t => c116 h _x4 t h8 h16 h1 _x19
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : ¬ p true 3 5 := fun t => c515 h h3 _x22 _x30 _x37 t h19
  have h22 : ¬ p true 0 5 := fun t => c505 h t _x22 _x29 _x37 h15 h19
  have h23 : ¬ p true 1 2 := fun t => c243 h h3 h20 _x37 _x30 t h5
  exact c1561 h _x23 h23 h6 h7 h22 _x31 h21 _x40
theorem c6759 (_x41 : p true 4 6) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c243 h _x27 _x24 _x37 _x30 t _x36
  have h1 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 _x37 t _x36
  have h2 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 _x30 _x37 t _x36
  have h3 : ¬ p true 3 5 := fun t => c6583 h h0 _x41 _x40 _x30 _x24 _x22 _x23 t _x27 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c1557 h _x23 h0 h2 h1 _x31 h3 _x40 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c1561 h _x23 h0 h2 h1 t _x31 h3 _x40)
  exact c505 h h5 _x22 _x29 _x37 _x41 h4
theorem c6760 (_x7 : p false 1 2) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 _x30 _x37 t _x36
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 _x37 t _x36
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 0 3 := fun t => c116 h _x4 t h1 _x7 h4 _x19
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 1 2 := fun t => c243 h _x27 h6 _x37 _x30 t _x36
  have h8 : ¬ p true 4 6 := fun t => c6759 h t h6 _x36 _x22 _x40 _x23 _x31 _x37 _x30 _x27 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c750 h h4 _x7 h1 t h9 _x19
  have h11 : ¬ p false 5 6 := fun t => c436 h _x4 h3 _x7 h4 t h9
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : ¬ p true 3 5 := fun t => c515 h _x27 _x22 _x30 _x37 t h13
  have h15 : ¬ p true 0 5 := fun t => c517 h t _x22 _x30 _x37 h12 h13
  exact c1561 h _x23 h7 h0 h2 h15 _x31 h14 _x40
theorem c6761 (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 0 3 := fun t => c243 h h0 t _x37 _x30 h2 h1
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c259 h h0 t _x37 _x29 h2 h1
  have h6 : ¬ p true 2 4 := fun t => c159 h h0 _x22 _x29 _x37 t h1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c171 h h0 _x22 _x30 _x37 t h1
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h11 : ¬ p false 5 6 := fun t => c644 h h4 _x2 h7 _x20 t h10
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c1385 h _x1 _x7 _x8 _x9 _x6 _x15 t h11)
  have h14 : ¬ p true 3 5 := fun t => c515 h h0 _x22 _x30 _x37 t h12
  have h15 : ¬ p false 2 5 := fun t => c648 h _x4 _x2 t h10 h13 _x20
  have h16 : ¬ p false 0 5 := fun t => c630 h t _x2 h9 h13 _x20 _x19
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : ¬ p true 3 6 := fun t => c375 h h0 h18 h17 h2 _x29 t
  have h20 : ¬ p true 4 6 := fun t => c777 h _x29 h2 h17 h12 t _x37
  exact c1643 h h3 h8 h14 h19 h5 h6 _x40 h20
theorem c6762 (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 2 3 := fun t => c171 h h3 _x22 _x30 _x37 t h4
  have h6 : ¬ p true 2 4 := fun t => c159 h h3 _x22 _x29 _x37 t h4
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : ¬ p false 1 4 := fun t => c88 h _x4 h0 h7 h2 h1 t
  have h10 : ¬ p false 1 3 := fun t => c84 h _x4 h0 h7 t h1 _x19
  have h11 : ¬ p false 0 1 := fun t => c62 h _x4 t h1 h2 h7 h8
  have h12 : ¬ p false 1 2 := fun t => c6760 h t h4 _x4 _x22 _x40 _x23 _x31 _x19 _x37 _x30 h3 _x29
  have h13 : ¬ p false 4 6 := fun t => c6761 h t h12 h11 h10 h9 _x15 _x4 _x22 _x40 h0 _x19 _x37 _x30 _x6 _x29
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c1386 h h11 h12 h10 h9 _x6 _x15 t h13)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c1384 h h11 h12 h10 h9 _x6 _x15 h13 t)
  exact c632 h _x4 h0 h7 h14 h15 _x19
theorem c6763 (_x36 : p true 2 6) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p false 0 1 := fun t => c62 h _x4 t h1 h0 _x12 _x13
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 1 3 := fun t => c84 h _x4 h3 _x12 t h1 _x19
  have h5 : ¬ p false 1 4 := fun t => c88 h _x4 h3 _x12 h0 h1 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c6762 h t _x4 _x22 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29)
  have h8 : ¬ p false 3 6 := fun t => c660 h _x4 h3 h7 t h0 _x19
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p false 1 2 := fun t => c6760 h t _x36 _x4 _x22 _x40 _x23 _x31 _x19 _x37 _x30 h9 _x29
  have h11 : ¬ p true 0 3 := fun t => c6759 h h6 t _x36 _x22 _x40 _x23 _x31 _x37 _x30 h9 _x29
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c1383 h h2 h10 h4 h5 _x6 h8 _x20 t)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  exact c696 h _x4 h13 h0 h12 h7 _x13
theorem c6764 (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c517 h _x26 _x22 _x30 _x37 _x39 t
  have h1 : ¬ p true 3 5 := fun t => c615 h _x27 _x26 t _x29 _x30 _x41
  exact c1542 h _x23 _x33 _x34 _x36 _x31 h1 _x40 h0
theorem c6765 (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c6764 h t _x36 _x33 _x41 _x34 _x39 _x22 _x40 _x23 _x31 _x37 _x30 _x27 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1544 h _x23 _x33 _x34 _x36 h0 _x31 _x40 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1546 h _x23 _x33 _x34 _x36 h0 _x31 t _x40)
  exact c515 h _x27 _x22 _x30 _x37 h2 h1
theorem c6766 (_x33 : ¬ p true 2 3) (_x20 : ¬ p false 4 6) (_x34 : ¬ p true 2 4) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c6762 h t _x4 _x22 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29)
  have h5 : ¬ p false 3 6 := fun t => c660 h _x4 h2 h4 t h3 _x19
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : ¬ p true 2 6 := fun t => c6763 h t h8 _x20 h1 _x4 _x22 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29
  exact c6765 h h9 _x33 _x29 h0 _x34 h6 _x22 _x40 _x23 _x31 _x37 _x30 h7
theorem c6767 (_x20 : ¬ p false 4 6) (_x34 : ¬ p true 2 4) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 1 6 := fun t => c6758 h t _x4 _x22 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c6766 h t _x20 _x34 _x4 _x22 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29)
  have h8 : ¬ p true 1 2 := fun t => c143 h h5 _x22 t h7 _x37 h6
  have h9 : ¬ p true 2 6 := fun t => c171 h h5 _x22 _x30 _x37 h7 t
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h11 : ¬ p false 0 3 := fun t => c126 h _x4 t h4 h3 h10 h0
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c6211 h _x30 h12 h6 _x22 h7 _x23 t h5 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c1547 h _x23 h8 _x34 h9 _x31 h13 _x40 t)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c1551 h _x23 h8 _x34 h9 t _x31 h13 _x40)
  exact c565 h h15 h12 _x37 _x30 h2 h14
theorem c6768 (_x41 : p true 4 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c171 h _x27 _x22 _x30 _x37 _x33 t
  have h1 : ¬ p true 1 2 := fun t => c143 h _x27 _x22 t _x33 _x37 _x41
  have h2 : ¬ p true 3 5 := fun t => c6211 h _x30 _x24 _x41 _x22 _x33 _x23 t _x27 _x29
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c1547 h _x23 h1 _x34 h0 _x31 h2 _x40 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c1551 h _x23 h1 _x34 h0 t _x31 h2 _x40)
  exact c565 h h4 _x24 _x37 _x30 _x32 h3
theorem c6769 (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c464 h _x4 _x2 _x15 _x21 _x10 t
  have h1 : ¬ p false 2 3 := fun t => c628 h _x4 _x2 t _x17 _x21 _x20
  have h2 : ¬ p false 1 2 := fun t => c436 h _x4 _x2 t _x10 _x21 _x20
  exact c1230 h _x1 h2 h0 _x11 _x3 h1 _x16 _x18
theorem c6770 (_x20 : p false 4 6) (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c660 h _x4 _x2 _x15 t _x17 _x19
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p false 0 1 := fun t => c412 h _x2 t _x10 _x19 _x20 _x15
  have h3 : ¬ p false 0 3 := fun t => c664 h t _x2 _x15 _x20 _x19 _x17
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c6769 h t h3 h2 _x20 h0 _x15 _x11 _x4 _x2 _x10 _x16 _x17
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c565 h t h4 _x37 _x30 h1 h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c462 h h8 _x2 _x15 _x20 t _x10
  have h10 : ¬ p false 1 2 := fun t => c488 h h8 _x4 _x20 _x15 t _x10
  have h11 : ¬ p false 2 3 := fun t => c726 h h8 _x4 _x20 _x15 t _x17
  exact c1230 h h2 h10 h9 _x11 h3 h11 _x16 h0
theorem c6771 (_x4 : p false 0 4) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c6757 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 1 6 := fun t => c6758 h t _x4 h0 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c6762 h t _x4 h0 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29)
  have h8 : ¬ p false 3 6 := fun t => c660 h _x4 h1 h7 t h3 _x19
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c6770 h t h7 h5 _x4 h1 h2 _x19 _x16 _x37 _x30 h3
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c6767 h h10 t _x4 h0 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29)
  have h13 : ¬ p true 2 3 := fun t => c155 h h4 h0 _x29 t h12 h11
  have h14 : ¬ p true 2 6 := fun t => c159 h h4 h0 _x29 _x37 h12 t
  have h15 : ¬ p true 1 2 := fun t => c147 h h4 h0 t h12 _x37 h9
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h18 : ¬ p false 0 3 := fun t => c116 h _x4 t h16 h17 h2 _x19
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c6583 h h15 h11 _x40 _x30 h19 h0 _x23 t h4 _x29
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c1552 h _x23 h15 h13 h14 _x31 h20 _x40 t)
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c1556 h _x23 h15 h13 h14 t _x31 h20 _x40)
  exact c565 h h22 h19 _x37 _x30 h6 h21
theorem c6772 (_x32 : p true 1 6) (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c239 h _x27 _x24 t _x34 _x30 _x32
  have h1 : ¬ p true 1 2 := fun t => c245 h _x27 _x24 _x37 _x34 t _x32
  exact c6747 h _x36 h0 _x32 h1 _x25 _x38 _x40 _x23 _x31 _x37 _x29
theorem c6773 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c6749 h _x33 _x36 _x28 _x25 t _x38 _x40 _x23 _x31 _x30 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1556 h _x23 _x28 _x33 _x36 t _x31 _x38 _x40)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c1887 h _x31 _x35 _x38 _x40 _x32 _x36 h0 t)
  exact c553 h h1 _x24 _x29 _x30 h2 _x42
theorem c6774 (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c159 h _x27 _x22 _x29 _x37 _x34 t
  have h1 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h2 : ¬ p true 4 6 := fun t => c227 h _x27 _x24 _x29 _x28 _x34 t
  exact c1887 h _x31 _x35 _x38 _x40 _x32 h0 h1 h2
theorem c6775 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c395 h _x27 _x22 _x30 _x34 t _x42
  have h1 : ¬ p true 3 5 := fun t => c515 h _x27 _x22 _x30 _x37 t _x42
  have h2 : ¬ p true 2 6 := fun t => c159 h _x27 _x22 _x29 _x37 _x34 t
  have h3 : ¬ p true 1 6 := fun t => c6772 h t _x24 h1 h2 _x34 _x25 _x40 _x23 _x31 _x37 _x30 _x27 _x29
  have h4 : ¬ p true 1 2 := fun t => c6774 h t h3 _x24 h0 h1 _x34 _x22 _x40 _x31 _x37 _x27 _x29
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c6773 h h4 t h3 _x24 h0 h1 _x42 h2 _x25 _x40 _x23 _x31 _x30 _x29)
  have h6 : ¬ p true 4 6 := fun t => c155 h _x27 _x22 _x29 h5 _x34 t
  have h7 : ¬ p true 3 6 := fun t => c167 h _x27 _x22 _x30 _x34 h5 t
  exact c1887 h _x31 h0 h1 _x40 h3 h2 h7 h6
theorem c6776 (_x42 : p true 5 6) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c6757 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 2 6 := fun t => c159 h h1 h0 _x29 _x37 _x34 t
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c6771 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h9 : ¬ p true 3 5 := fun t => c515 h h1 h0 _x30 _x37 t _x42
  have h10 : ¬ p true 2 5 := fun t => c395 h h1 h0 _x30 _x34 t _x42
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p true 0 3 := fun t => c6775 h t _x42 _x34 h5 h0 _x40 _x23 _x31 _x37 _x30 h1 _x29
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c340 h h13 h6 h3 t h7 h8
  have h15 : ¬ p false 4 6 := fun t => c664 h h13 h6 h3 t _x19 h8
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : ¬ p true 2 3 := fun t => c257 h h1 h5 _x34 t _x29 h16
  have h18 : ¬ p true 0 5 := fun t => c597 h t h5 _x37 _x29 h16 _x42
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c6747 h h2 h17 h16 t h5 h9 _x40 _x23 _x31 _x37 _x29)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : ¬ p true 3 6 := fun t => c147 h h1 h0 h19 _x34 _x37 t
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : ¬ p false 0 1 := fun t => c288 h h13 t h7 h11 h3 h22
  have h24 : ¬ p false 1 2 := fun t => c368 h h20 h13 h22 h3 t h7
  have h25 : ¬ p false 2 4 := fun t => c698 h h20 h13 h22 h3 t _x19
  have h26 : ¬ p false 1 3 := fun t => c342 h h20 h6 h3 h22 t h7
  exact c1280 h h23 h24 h26 h14 h4 h25 _x16 h15
theorem c6777 (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) : False := by
  have h0 : ¬ p false 1 2 := fun t => c316 h _x3 _x2 t _x10 _x21 _x18
  have h1 : ¬ p false 2 4 := fun t => c640 h _x3 _x2 t _x19 _x21 _x18
  exact c1280 h _x1 h0 _x8 _x11 _x4 h1 _x16 _x20
theorem c6778 (_x3 : p false 0 3) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c6776 h t _x34 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c6757 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 2 6 := fun t => c159 h h3 h2 _x29 _x37 _x34 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c6771 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h11 : ¬ p false 1 6 := fun t => c340 h _x3 h8 h5 t h9 h10
  have h12 : ¬ p false 4 6 := fun t => c664 h _x3 h8 h5 t _x19 h10
  have h13 : ¬ p false 1 3 := fun t => c344 h _x3 h8 h5 h1 h9 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h16 : ¬ p true 2 3 := fun t => c257 h h3 h7 _x34 t _x29 h14
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 0 1 := fun t => c294 h _x3 t h9 h1 h5 h17
  have h19 : ¬ p false 3 6 := fun t => c6777 h t h18 h13 h12 h11 _x3 h1 h6 h8 h9 _x19 _x16
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c147 h h3 h2 t _x34 _x37 h20
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c6603 h h21 t h7 h20 h4 h0 _x31 h15 _x40 h2 _x23 h3 _x29)
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c6747 h h4 h16 h14 h21 h7 t _x40 _x23 _x31 _x37 _x29)
  exact c615 h h3 h22 h23 _x29 _x30 h15
theorem c6779 (_x39 : p true 3 6) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 2 6 := fun t => c159 h h0 _x22 _x29 _x37 _x34 t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h3 : ¬ p true 2 3 := fun t => c167 h h0 _x22 _x30 _x34 t _x39
  have h4 : ¬ p true 1 2 := fun t => c147 h h0 _x22 t _x34 _x37 _x39
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c6452 h h4 t _x31 _x25 _x42 _x40 _x39 h3 _x22 _x23 _x29)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c6749 h h3 h1 h4 _x25 _x39 t _x40 _x23 _x31 _x30 _x29)
  have h9 : ¬ p true 4 6 := fun t => c6583 h h4 t _x40 _x30 _x24 _x22 _x23 h8 h0 _x29
  have h10 : ¬ p true 1 6 := fun t => c617 h h0 h7 h8 _x37 _x30 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  exact c746 h h12 h6 h5 h2 _x19 h11
theorem c6780 (_x12 : p false 2 3) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x2 : p false 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 1 2 := fun t => c746 h _x11 t _x12 h1 _x19 _x20
  have h4 : ¬ p false 0 5 := fun t => c328 h t _x2 _x12 _x18 _x11 h0
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h7 : ¬ p true 1 6 := fun t => c245 h h2 _x24 _x37 _x34 h5 t
  have h8 : ¬ p true 3 5 := fun t => c135 h h6 _x25 _x34 h5 _x29 t
  have h9 : ¬ p true 2 5 := fun t => c111 h h6 _x24 _x29 _x30 _x34 t
  exact c6774 h h5 h7 _x24 h9 h8 _x34 _x22 _x40 _x31 _x37 h2 _x29
theorem c6781 (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c1887 h _x31 t _x38 _x40 _x32 _x36 _x39 _x41)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1897 h t _x31 _x38 _x40 _x32 _x36 _x39 _x41)
  exact c39 h h1 _x22 _x29 _x37 _x34 h0
theorem c6782 (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c159 h _x27 _x22 _x29 _x37 _x34 t
  have h1 : ¬ p true 4 6 := fun t => c155 h _x27 _x22 _x29 _x33 _x34 t
  have h2 : ¬ p true 1 6 := fun t => c239 h _x27 _x24 _x33 _x34 _x30 t
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c6781 h t h2 h1 _x39 h0 _x34 _x22 _x40 _x31 _x37 _x29)
  have h4 : ¬ p true 2 5 := fun t => c43 h _x25 _x22 _x29 h3 t _x34
  exact c6224 h _x30 h4 h2 _x34 h0 _x40 h1 _x31 _x22 _x33 h3 _x27
theorem c6783 (_x11 : p false 1 6) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x2 : p false 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 2 6 := fun t => c159 h h0 _x22 _x29 _x37 _x34 t
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 0 1 := fun t => c292 h _x2 t h4 h3 _x18 h2
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p false 2 4 := fun t => c858 h _x11 h4 _x19 t _x12 _x18
  have h8 : ¬ p false 1 4 := fun t => c844 h _x11 t _x19 h3 _x12 h2
  have h9 : ¬ p false 0 5 := fun t => c328 h t _x2 _x12 _x18 _x11 h4
  have h10 : ¬ p false 4 6 := fun t => c6780 h _x12 t _x11 _x18 h6 _x34 _x25 _x22 _x40 _x2 _x31 _x19 _x37 _x30 _x6 _x29
  exact c1020 h h5 _x3 h9 _x6 h8 h7 _x16 h10
theorem c6784 (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c6771 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c6757 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 2 6 := fun t => c159 h h4 h2 _x29 _x37 _x34 t
  have h6 : ¬ p true 5 6 := fun t => c6776 h t _x34 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h7 : ¬ p false 0 3 := fun t => c6778 h t _x34 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c6779 h t h8 h6 _x34 h1 h2 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p true 2 3 := fun t => c6782 h t h9 h8 _x34 h1 h2 _x40 _x31 _x37 _x30 h4 _x29
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c6783 h t h12 h10 h7 _x34 h1 h2 _x40 h3 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c6772 h h14 h8 t h5 _x34 h1 _x40 _x23 _x31 _x37 _x30 h4 _x29)
  have h16 : ¬ p true 1 2 := fun t => c245 h h4 h8 _x37 _x34 t h14
  have h17 : ¬ p true 0 5 := fun t => c617 h h4 t h15 _x37 _x30 h14
  exact c1554 h _x23 h16 h11 h5 h17 _x31 _x40 h6
theorem c6785 (_x38 : p true 3 5) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c515 h _x27 _x22 _x30 _x37 _x38 t
  have h1 : ¬ p true 0 5 := fun t => c617 h _x27 t _x38 _x37 _x30 _x32
  have h2 : ¬ p true 2 6 := fun t => c6732 h _x25 _x34 t h1 _x38 _x40 _x23 _x31 _x37 _x30 _x27 _x29
  exact c1544 h _x23 _x33 _x34 h2 h1 _x31 _x40 h0
theorem c6786 (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c1542 h _x23 _x33 _x34 t _x31 _x38 _x40 _x42)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c1557 h _x23 t _x33 _x34 _x31 _x38 _x40 _x42)
  exact c243 h _x27 _x24 _x37 _x30 h1 h0
theorem c6787 (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x18 : p false 3 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p false 1 6 := fun t => c858 h t h1 _x19 h0 h2 _x18
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c6785 h t h4 _x33 _x34 _x25 _x22 _x40 _x23 _x31 _x37 _x30 _x27 _x29
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c6786 h t h5 _x33 _x24 _x34 _x40 _x23 _x31 _x37 _x30 _x27)
  have h7 : ¬ p true 0 5 := fun t => c597 h t _x25 _x37 _x29 h4 h6
  have h8 : ¬ p true 2 6 := fun t => c6743 h t h7 _x25 _x34 h5 _x40 _x23 _x31 _x37 _x30 _x27 _x29
  exact c1546 h _x23 _x33 _x34 h8 h7 _x31 h5 _x40
theorem c6788 (_x32 : p true 1 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x18 : p false 3 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 4 6 := fun t => c6768 h t _x33 _x24 _x34 _x32 _x22 _x40 _x23 _x31 _x37 _x30 h3 _x29
  have h5 : ¬ p true 1 2 := fun t => c261 h h3 _x25 _x37 _x33 t _x32
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  exact c762 h h1 h7 h0 h6 _x18 h2
theorem c6789 (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c6787 h t _x24 h0 _x34 _x25 _x22 _x40 _x23 _x31 _x19 _x37 _x30 h5 _x29)
  have h7 : ¬ p true 2 6 := fun t => c171 h h5 _x22 _x30 _x37 h6 t
  have h8 : ¬ p true 1 6 := fun t => c6788 h t h6 _x24 h0 _x34 _x25 _x22 _x40 _x23 _x31 _x37 _x30 _x6 _x29
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 1 2 := fun t => c758 h h9 t h1 _x19 h4 h0
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c143 h h5 _x22 h11 h6 _x37 t
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c448 h t h2 h1 h13 h9 h3
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c123 h h15 _x24 _x37 _x30 h11 t
  have h17 : ¬ p true 3 5 := fun t => c131 h h15 _x25 _x30 h11 h6 t
  exact c1887 h _x31 h16 h17 _x40 h8 h7 _x39 h12
theorem c6790 (_x11 : p false 1 6) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c6757 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 2 6 := fun t => c171 h h1 h0 _x30 _x37 _x33 t
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c6784 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c6771 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h11 : ¬ p false 0 3 := fun t => c340 h t h8 h3 _x11 h9 h10
  have h12 : ¬ p false 1 3 := fun t => c814 h _x11 t h10 _x19 h5 h3
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c6789 h h13 t h4 h7 h0 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c6744 h h7 h4 _x29 h14 t _x40 _x23 _x31 _x37 _x30 h1)
  have h16 : ¬ p true 1 2 := fun t => c251 h h1 h7 _x30 t _x33 h14
  have h17 : ¬ p true 5 6 := fun t => c515 h h1 h0 _x30 _x37 h15 t
  have h18 : ¬ p true 4 6 := fun t => c6211 h _x30 h13 t h0 _x33 _x23 h15 h1 _x29
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h22 : ¬ p false 3 6 := fun t => c758 h _x11 h19 h5 _x19 h10 t
  have h23 : ¬ p false 2 3 := fun t => c746 h _x11 h19 t h10 _x19 h21
  have h24 : ¬ p false 0 5 := fun t => c438 h t h8 h19 _x11 h21 _x19
  have h25 : ¬ p false 0 1 := fun t => c428 h h8 t _x11 h20 _x19 h5
  exact c5794 h h12 h25 h6 _x16 h22 h24 _x19 h19 h9 h21 h23
theorem c6791 (_x38 : p true 3 5) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c171 h _x27 _x22 _x30 _x37 _x33 t
  have h1 : ¬ p true 5 6 := fun t => c515 h _x27 _x22 _x30 _x37 _x38 t
  exact c6222 h _x32 _x37 h1 _x30 _x34 h0 _x40 _x25 _x31 _x33 _x23 _x38 _x27
theorem c6792 (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c6784 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h1 : ¬ p false 0 4 := fun t => c6771 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c6757 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 2 6 := fun t => c171 h h4 h3 _x30 _x37 _x33 t
  have h6 : ¬ p false 1 6 := fun t => c6790 h t _x33 _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c261 h h4 h2 _x37 _x33 t h7
  have h9 : ¬ p true 3 5 := fun t => c6791 h t h7 _x33 h0 h2 h3 _x40 _x23 _x31 _x37 _x30 h4
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c1547 h _x23 h8 h0 h5 _x31 h9 _x40 t)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c1551 h _x23 h8 h0 h5 t _x31 h9 _x40)
  exact c597 h h11 h2 _x37 _x29 h7 h10
theorem c6793 (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p true 3 5 := fun t => c6785 h t _x32 _x33 _x34 _x25 _x22 _x40 _x23 _x31 _x37 _x30 h2 _x29
  have h4 : ¬ p true 3 6 := fun t => c6744 h _x25 _x34 _x29 t h3 _x40 _x23 _x31 _x37 _x30 h2
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 0 3 := fun t => c6789 h t h4 _x34 _x25 _x22 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c640 h h7 h1 h0 _x19 t h5
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 0 5 := fun t => c597 h t _x25 _x37 _x29 _x32 h9
  have h11 : ¬ p true 2 6 := fun t => c6743 h t h10 _x25 _x34 h3 _x40 _x23 _x31 _x37 _x30 h2 _x29
  exact c1546 h _x23 _x33 _x34 h11 h10 _x31 h3 _x40
theorem c6794 (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c6757 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29)
  have h4 : ¬ p false 0 4 := fun t => c6771 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c6784 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c6792 h t _x40 _x23 _x31 _x19 _x16 _x37 _x30 _x6 _x29
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 1 6 := fun t => c6793 h t h8 h6 h5 h3 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c858 h h11 h0 _x19 h7 h9 t
  have h13 : ¬ p false 4 6 := fun t => c854 h h11 h0 h1 h9 h7 t
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c6744 h h5 h6 _x29 h14 t _x40 _x23 _x31 _x37 _x30 h2)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c6765 h t h8 _x29 h15 h6 h14 h3 _x40 _x23 _x31 _x37 _x30 h2)
  have h18 : ¬ p true 0 5 := fun t => c615 h h2 t h16 _x29 _x30 h15
  exact c6732 h h5 h6 h17 h18 h16 _x40 _x23 _x31 _x37 _x30 h2 _x29
theorem c6795 (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c503 h _x27 _x22 _x29 _x37 _x40 t
  have h1 : ¬ p true 3 5 := fun t => c519 h _x27 _x22 _x30 _x40 t _x39
  have h2 : ¬ p true 0 5 := fun t => c619 h _x27 t _x40 _x30 _x29 _x39
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c1560 h _x23 t _x33 _x34 h2 _x31 h1 h0)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c1545 h _x23 _x33 _x34 t h2 _x31 h1 h0)
  exact c259 h _x27 _x25 _x37 _x29 h3 h4
theorem c6796 (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 5 6 := fun t => c503 h _x27 _x22 _x29 _x37 _x40 t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p true 3 6 := fun t => c6795 h t _x33 _x25 _x34 _x22 _x40 _x23 _x31 _x37 _x30 _x27 _x29
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c858 h t h2 _x19 h0 h3 h5
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c621 h _x27 t _x40 _x37 _x29 h7
  have h9 : ¬ p true 3 5 := fun t => c605 h _x27 _x25 _x40 t _x29 h7
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c1560 h _x23 t _x33 _x34 h8 _x31 h9 h1)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c1545 h _x23 _x33 _x34 t h8 _x31 h9 h1)
  exact c259 h _x27 _x25 _x37 _x29 h10 h11
theorem c6797 (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c171 h _x27 _x22 _x30 _x37 _x33 t
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c1550 h _x23 t _x34 h0 _x26 _x31 _x38 _x42)
  have h2 : ¬ p true 3 6 := fun t => c251 h _x27 _x25 _x30 h1 _x33 t
  have h3 : ¬ p true 1 6 := fun t => c261 h _x27 _x25 _x37 _x33 h1 t
  have h4 : ¬ p true 4 6 := fun t => c143 h _x27 _x22 h1 _x33 _x37 t
  exact c1907 h _x26 _x31 _x35 _x38 h3 h0 h2 h4
theorem c6798 (_x26 : p true 0 5) (_x33 : p true 2 3) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 3 6 := fun t => c619 h h1 _x26 _x40 _x30 _x29 t
  have h3 : ¬ p true 1 6 := fun t => c621 h h1 _x26 _x40 _x37 _x29 t
  have h4 : ¬ p true 1 2 := fun t => c23 h _x26 _x22 t _x33 _x37 _x40
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  exact c758 h h6 h7 _x13 _x19 h0 h5
theorem c6799 (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 5 6 := fun t => c503 h h1 _x22 _x29 _x37 _x40 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c6796 h t _x25 _x34 _x22 _x40 _x23 _x31 _x19 _x37 _x30 h1 _x29)
  have h4 : ¬ p true 2 5 := fun t => c37 h _x25 _x22 _x29 h3 t _x40
  have h5 : ¬ p true 0 5 := fun t => c6798 h t h3 h0 _x22 _x40 _x19 _x37 _x30 _x6 _x29
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c6797 h h5 t h4 h3 _x25 _x34 h2 _x22 _x23 _x31 _x37 _x30 h1)
  have h7 : ¬ p true 3 6 := fun t => c519 h h1 _x22 _x30 _x40 h6 t
  have h8 : ¬ p true 4 6 := fun t => c507 h h1 _x22 _x29 h6 _x40 t
  have h9 : ¬ p true 1 6 := fun t => c605 h h1 _x25 _x40 h6 _x29 t
  have h10 : ¬ p true 1 2 := fun t => c25 h _x25 _x22 t h3 h6 _x40
  exact c1597 h _x23 h10 _x34 h4 h9 h7 h8 h2
theorem c6800 (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c6799 h t _x34 _x22 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 5 6 := fun t => c503 h h3 _x22 _x29 _x37 _x40 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h9 : ¬ p true 2 6 := fun t => c171 h h3 _x22 _x30 _x37 _x33 t
  have h10 : ¬ p true 0 5 := fun t => c6798 h t _x33 h2 _x22 _x40 _x19 _x37 _x30 _x6 _x29
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : ¬ p false 0 1 := fun t => c414 h h1 t h6 h5 h11 h2
  have h14 : ¬ p false 0 3 := fun t => c696 h h1 t h8 h5 h11 h2
  have h15 : ¬ p false 3 6 := fun t => c712 h h12 h1 h2 h11 t h8
  have h16 : ¬ p false 1 6 := fun t => c460 h h1 h7 h11 t h6 _x19
  have h17 : ¬ p false 3 4 := fun t => c666 h h1 h7 h11 h5 h8 t
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h19 : ¬ p false 4 6 := fun t => c6769 h h5 h14 h13 t h15 h11 h16 h1 h7 h6 h17 h8
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h21 : ¬ p true 3 5 := fun t => c575 h h3 h18 t _x40 _x30 h20
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c1550 h _x23 t _x34 h9 h10 _x31 h21 h4)
  exact c143 h h3 _x22 h23 _x33 _x37 h22
theorem c6801 (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 5 6 := fun t => c503 h h0 _x22 _x29 _x37 _x40 t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 0 4 := fun t => c6799 h t _x34 _x22 _x40 _x23 _x31 _x19 _x37 _x30 _x6 _x29
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p true 2 3 := fun t => c6800 h t _x34 _x22 _x19 _x40 _x31 _x23 _x37 _x30 _x6 _x29
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c632 h h8 h4 h10 t h2 _x19
  have h12 : ¬ p false 1 4 := fun t => c88 h h8 h4 h10 h5 h3 t
  have h13 : ¬ p false 1 3 := fun t => c84 h h8 h4 h10 t h3 _x19
  have h14 : ¬ p false 4 6 := fun t => c628 h h8 h4 h10 h5 h2 t
  have h15 : ¬ p false 0 1 := fun t => c62 h h8 t h3 h5 h10 h6
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h17 : ¬ p true 3 5 := fun t => c519 h h0 _x22 _x30 _x40 t h16
  have h18 : ¬ p true 0 5 := fun t => c619 h h0 t _x40 _x30 _x29 h16
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c1560 h _x23 t h9 _x34 h18 _x31 h17 h1)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c1545 h _x23 h9 _x34 t h18 _x31 h17 h1)
  have h21 : ¬ p true 0 3 := fun t => c243 h h0 t _x37 _x30 h19 h20
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h23 : ¬ p false 2 6 := fun t => c696 h h8 h22 h5 h2 t h6
  have h24 : ¬ p false 1 2 := fun t => c126 h h8 h22 h5 h3 t h6
  exact c1386 h h15 h24 h13 h12 _x6 h23 h11 h14
theorem c6802 (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 2 6 := fun t => c159 h h1 _x22 _x29 _x37 _x34 t
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c1555 h _x23 t _x33 h2 _x26 _x31 _x38 _x42)
  have h10 : ¬ p true 3 6 := fun t => c147 h h1 _x22 h9 _x34 _x37 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c658 h h8 h6 h3 h11 t _x19
  have h13 : ¬ p false 0 1 := fun t => c296 h h6 t h5 h4 h11 h0
  have h14 : ¬ p false 0 4 := fun t => c660 h t h6 h3 h11 h7 _x19
  have h15 : ¬ p false 1 3 := fun t => c342 h h8 h6 h3 h11 t h5
  have h16 : ¬ p false 4 6 := fun t => c630 h h8 h6 h0 h11 t _x19
  have h17 : ¬ p false 1 6 := fun t => c328 h h8 h6 h0 h11 t h5
  have h18 : ¬ p false 0 3 := fun t => c6777 h h11 h13 h15 h16 h17 t h4 h14 h6 h5 _x19 h12
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  exact c227 h h1 h20 _x29 h9 _x34 h19
theorem c6803 (_x26 : p true 0 5) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x40 : p true 4 5) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 3 6 := fun t => c619 h h1 _x26 _x40 _x30 _x29 t
  have h3 : ¬ p true 1 6 := fun t => c621 h h1 _x26 _x40 _x37 _x29 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : ¬ p false 0 1 := fun t => c296 h _x2 t _x10 _x21 h4 _x12
  have h7 : ¬ p false 2 4 := fun t => c858 h h5 _x10 _x19 t _x12 h4
  have h8 : ¬ p false 0 5 := fun t => c328 h t _x2 _x12 h4 h5 _x10
  have h9 : ¬ p false 0 3 := fun t => c340 h t _x2 _x15 h5 _x10 h0
  have h10 : ¬ p false 1 4 := fun t => c844 h h5 t _x19 h0 _x12 _x15
  have h11 : ¬ p false 3 4 := fun t => c860 h h5 _x10 _x19 t _x12 _x15
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c1020 h h6 h9 h8 _x6 h10 h7 h11 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h14 : ¬ p false 1 2 := fun t => c746 h h5 t _x12 h0 _x19 h12
  have h15 : ¬ p true 1 2 := fun t => c107 h _x26 h13 _x29 t _x34 _x40
  exact c7 h h14 h15
theorem c6804 (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c6801 h t _x22 _x19 _x40 _x31 _x23 _x37 _x30 _x6 _x29)
  have h2 : ¬ p true 2 6 := fun t => c159 h h0 _x22 _x29 _x37 h1 t
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c503 h h0 _x22 _x29 _x37 _x40 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : ¬ p true 0 5 := fun t => c6803 h t h8 h3 h1 h5 _x19 _x40 h6 h7 _x37 _x30 _x6 _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c6802 h h9 t _x33 h1 h4 _x22 _x19 _x31 _x23 _x37 _x6 _x29)
  have h12 : ¬ p true 3 6 := fun t => c519 h h0 _x22 _x30 _x40 h11 t
  have h13 : ¬ p true 4 6 := fun t => c507 h h0 _x22 _x29 h11 _x40 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  exact c630 h h10 h7 h8 h14 h15 _x19
theorem c6805 (_x22 : p true 0 1) (_x19 : p false 4 5) (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c6801 h t _x22 _x19 _x40 _x31 _x23 _x37 _x30 _x6 _x29)
  have h4 : ¬ p true 2 6 := fun t => c159 h h2 _x22 _x29 _x37 h3 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c6804 h t _x22 _x19 _x40 _x31 _x23 _x37 _x30 _x6 _x29)
  have h7 : ¬ p true 4 6 := fun t => c155 h h2 _x22 _x29 h6 h3 t
  have h8 : ¬ p true 3 6 := fun t => c167 h h2 _x22 _x30 h3 h6 t
  have h9 : ¬ p true 0 5 := fun t => c35 h t _x22 _x29 h6 h3 _x40
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h13 : ¬ p false 0 3 := fun t => c664 h t h0 h5 h10 _x19 h1
  have h14 : ¬ p false 0 4 := fun t => c660 h t h0 h5 h11 h1 _x19
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h17 : ¬ p true 2 5 := fun t => c55 h h15 _x22 _x30 _x40 t h6
  have h18 : ¬ p true 1 6 := fun t => c239 h h2 h15 h6 h3 _x30 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c1907 h h9 _x31 h17 t h18 h4 h8 h7)
  have h21 : ¬ p false 1 2 := fun t => c318 h h12 h0 t h19 h11 h1
  have h22 : ¬ p true 1 2 := fun t => c25 h h16 _x22 t h6 h20 _x40
  exact c7 h h21 h22
theorem c6825 (_x37 : p true 3 4) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c161 h _x23 _x22 _x29 _x37 t _x36
  have h1 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 _x37 t _x36
  exact c1803 h _x25 _x30 h1 h0 _x26 _x35 _x38 _x42
theorem c6826 (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p true 3 4 := fun t => c6825 h t _x26 _x35 _x25 _x36 _x38 _x22 _x30 _x23 _x42 _x27 _x29
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c1798 h _x25 _x30 h4 t _x26 _x35 _x38 _x42)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c1808 h _x25 _x30 t h4 _x26 _x35 _x38 _x42)
  have h7 : ¬ p true 3 6 := fun t => c165 h _x23 _x22 _x29 t h5 h6
  have h8 : ¬ p true 2 3 := fun t => c155 h _x27 _x22 _x29 t h6 h5
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : ¬ p false 1 6 := fun t => c592 h h3 h0 h2 t h9 h1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c217 h t _x23 h6 h5 h11 _x29
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c1693 h h12 h8 h4 h7 _x26 _x35 t _x42)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c1695 h h12 h8 h4 h7 _x26 t _x35 _x42)
  exact c413 h _x23 _x22 h14 h13 h5 _x36
theorem c6827 (_x34 : p true 2 4) (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x9 : p false 1 4) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p true 2 3 := fun t => c155 h _x27 _x22 _x29 t _x34 _x41
  have h4 : ¬ p true 3 6 := fun t => c165 h _x23 _x22 _x29 t _x41 _x34
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : ¬ p false 1 6 := fun t => c834 h t _x9 h0 h5 h1 h2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c217 h t _x23 _x34 _x41 h7 _x29
  have h9 : ¬ p true 4 5 := fun t => c419 h _x26 _x22 h7 _x36 _x34 t
  have h10 : ¬ p true 1 5 := fun t => c449 h _x26 _x23 _x34 _x41 h7 t
  exact c1692 h h8 h3 _x37 h4 h10 _x35 h9 _x42
theorem c6828 (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c1807 h _x25 _x30 _x34 _x37 t _x35 _x38 _x42)
  have h8 : ¬ p true 3 6 := fun t => c343 h _x26 _x23 _x36 t _x29 h7
  have h9 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 h7 _x29 t _x36
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : ¬ p false 1 6 := fun t => c830 h t h4 h6 h1 h3 h10
  have h13 : ¬ p false 0 2 := fun t => c654 h h2 t h1 h5 h10 h0
  have h14 : ¬ p false 1 2 := fun t => c774 h h4 t h1 h5 h10 h0
  have h15 : ¬ p false 1 5 := fun t => c828 h t h4 h6 h11 h10 h5
  have h16 : ¬ p false 1 3 := fun t => c824 h h4 t h10 h5 h1 h6
  have h17 : ¬ p false 0 6 := fun t => c710 h t h2 h6 h1 h3 h10
  have h18 : ¬ p false 0 3 := fun t => c704 h h2 t h10 h5 h1 h6
  have h19 : ¬ p false 0 5 := fun t => c708 h t h2 h6 h11 h10 h5
  exact c874 h h13 h18 h19 h17 h14 h16 h15 h12
theorem c6829 (_x37 : ¬ p true 3 4) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c6826 h t _x35 _x25 _x36 _x38 _x22 _x30 _x23 _x42 _x27 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c6828 h t _x37 h0 _x35 _x25 _x36 _x38 _x30 _x23 _x42 _x27 _x29)
  have h7 : ¬ p true 4 6 := fun t => c6827 h h6 t _x37 h0 _x35 _x36 _x22 h3 _x23 _x42 _x27 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c1797 h _x25 _x30 _x37 h7 t _x35 _x38 _x42)
  have h10 : ¬ p true 3 6 := fun t => c343 h h0 _x23 _x36 t _x29 h9
  have h11 : ¬ p true 2 3 := fun t => c373 h _x27 h0 h9 _x29 t _x36
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : ¬ p false 0 2 := fun t => c654 h h2 t h1 h4 h12 h5
  have h15 : ¬ p false 1 2 := fun t => c774 h h3 t h1 h4 h12 h5
  have h16 : ¬ p false 1 6 := fun t => c834 h t h3 h5 h13 h1 h4
  have h17 : ¬ p false 0 6 := fun t => c714 h t h2 h5 h13 h1 h4
  have h18 : ¬ p false 0 3 := fun t => c676 h h2 t h13 h1 h4 h8
  have h19 : ¬ p false 1 5 := fun t => c848 h t h3 h8 h12 h13 h1
  have h20 : ¬ p false 0 5 := fun t => c728 h t h2 h8 h12 h13 h1
  have h21 : ¬ p false 1 3 := fun t => c796 h h3 t h13 h1 h4 h8
  exact c874 h h14 h18 h20 h17 h15 h21 h19 h16
theorem c6830 (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c6826 h t _x35 _x25 _x36 _x38 _x22 _x30 _x23 _x42 _x27 _x29)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c6829 h t _x35 _x25 _x36 _x38 _x22 _x30 _x23 _x42 _x27 _x29)
  have h7 : ¬ p true 4 6 := fun t => c161 h _x23 _x22 _x29 h6 t _x36
  have h8 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 h6 t _x36
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c1802 h _x25 _x30 h8 h7 t _x35 _x38 _x42)
  have h12 : ¬ p true 3 6 := fun t => c343 h h5 _x23 _x36 t _x29 h11
  have h13 : ¬ p true 2 3 := fun t => c373 h _x27 h5 h11 _x29 t _x36
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : ¬ p false 0 2 := fun t => c648 h h0 t h4 h1 h14 h9
  have h17 : ¬ p false 1 2 := fun t => c768 h h2 t h4 h1 h14 h9
  have h18 : ¬ p false 1 6 := fun t => c830 h t h2 h10 h4 h1 h14
  have h19 : ¬ p false 1 5 := fun t => c828 h t h2 h10 h15 h14 h3
  have h20 : ¬ p false 1 3 := fun t => c824 h h2 t h14 h3 h4 h10
  have h21 : ¬ p false 0 6 := fun t => c710 h t h0 h10 h4 h1 h14
  have h22 : ¬ p false 0 3 := fun t => c704 h h0 t h14 h3 h4 h10
  have h23 : ¬ p false 0 5 := fun t => c728 h t h0 h9 h14 h15 h4
  exact c874 h h16 h22 h23 h21 h17 h20 h19 h18
theorem c6831 (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 _x31 _x29 t _x36
  have h1 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 _x31 _x35 _x36
  exact c1644 h h1 h0 _x38 _x39 _x25 _x30 _x40 _x41
theorem c6832 (_x37 : p true 3 4) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c283 h _x26 _x22 _x29 t _x36 _x35
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 4 6 := fun t => c161 h _x23 _x22 _x29 _x37 t _x36
  have h6 : ¬ p true 4 5 := fun t => c41 h _x23 _x22 _x29 _x37 t _x35
  have h7 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 _x37 t _x36
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : ¬ p true 1 5 := fun t => c6831 h t h6 h5 h0 _x26 _x35 _x25 _x36 _x38 _x30 _x27 _x29
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c590 h t h2 h4 h11 h3 h1
  have h13 : ¬ p false 2 3 := fun t => c828 h h11 h4 h9 t h1 _x21
  have h14 : ¬ p false 2 6 := fun t => c832 h h11 h4 h9 t h1 h3
  have h15 : ¬ p false 0 3 := fun t => c584 h h2 t h1 _x21 h11 h4
  have h16 : ¬ p false 0 1 := fun t => c528 h h2 t h11 h3 h1 h8
  have h17 : ¬ p false 1 2 := fun t => c762 h h11 t h9 h8 h1 h3
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h19 : ¬ p true 1 6 := fun t => c377 h _x27 _x26 _x35 h18 _x29 t
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c592 h t h2 h4 h20 h1 h3
  have h22 : ¬ p false 2 5 := fun t => c830 h h20 h4 h9 t h3 h1
  exact c924 h h16 h15 h21 h12 h17 h13 h22 h14
theorem c6833 (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x21 : p false 5 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c828 h _x10 _x9 _x13 t _x18 _x21
  have h1 : ¬ p false 2 6 := fun t => c832 h _x10 _x9 _x13 t _x18 _x17
  have h2 : ¬ p false 1 2 := fun t => c762 h _x10 t _x13 _x20 _x18 _x17
  have h3 : ¬ p false 2 5 := fun t => c830 h _x11 _x9 _x13 t _x17 _x18
  exact c924 h _x1 _x3 _x5 _x6 h2 h0 h3 h1
theorem c6835 (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c37 h _x25 _x22 t _x33 _x35 _x40
  have h1 : ¬ p true 1 2 := fun t => c33 h _x24 _x22 t _x35 _x40 _x37
  exact c1387 h h1 h0 _x30 _x31 _x36 _x39 _x41 _x42
end A5.SevenCert
