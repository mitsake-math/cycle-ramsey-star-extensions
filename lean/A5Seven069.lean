import A5Seven068
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c15045 (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : ¬ p true 0 5 := fun t => c15039 h t _x42 _x34 _x3 _x27 _x29 _x7
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15044 h t _x22 _x38 _x42 _x34 _x3 _x27 _x29 _x7)
  have h11 : ¬ p false 3 6 := fun t => c698 h h2 _x3 t h10 h5 h4
  have h12 : ¬ p false 0 6 := fun t => c694 h t _x3 h0 h4 h5 h10
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : ¬ p true 2 5 := fun t => c775 h h6 h9 t _x42 h13 h7
  have h15 : ¬ p true 0 2 := fun t => c195 h _x27 t h9 h6 h7 h13
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : ¬ p false 1 4 := fun t => c104 h _x3 h17 h16 h4 t h8
  have h19 : ¬ p false 1 5 := fun t => c96 h _x3 h17 h5 h4 t h8
  have h20 : ¬ p false 0 1 := fun t => c44 h h17 t h8 h0 h4 h5
  have h21 : ¬ p false 4 6 := fun t => c664 h _x3 h17 h10 t h4 h0
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c1373 h h20 _x7 h18 h19 h12 h11 h21 t)
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h24 : ¬ p false 0 4 := fun t => c696 h t _x3 h0 h22 h10 h5
  have h25 : ¬ p true 0 4 := fun t => c535 h t _x22 h23 _x42 h13 h7
  exact c4 h h24 h25
theorem c15046 (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c15039 h t _x42 _x34 _x3 _x27 _x29 _x7
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h10 : ¬ p true 0 1 := fun t => c15045 h t _x38 _x42 _x34 _x3 _x27 _x29 _x7
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c44 h t h11 h7 h9 h3 h4
  have h13 : ¬ p false 2 3 := fun t => c34 h h1 h11 h7 t h4 h3
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : ¬ p true 3 6 := fun t => c195 h _x27 h14 h8 h5 h6 t
  have h17 : ¬ p true 1 6 := fun t => c207 h _x27 h14 h15 h6 h5 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 2 6 := fun t => c698 h h1 _x3 h18 t h4 h3
  have h21 : ¬ p false 4 6 := fun t => c510 h h1 h11 h7 h18 t h3
  have h22 : ¬ p false 0 4 := fun t => c540 h t h11 h19 h18 h9 h3
  have h23 : ¬ p false 3 4 := fun t => c538 h h1 h11 h19 h18 t h3
  have h24 : ¬ p false 1 4 := fun t => c578 h h1 _x3 h18 h19 t h3
  exact c1480 h h12 _x7 h13 h20 h22 h24 h23 h21
theorem c15047 (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 5 := fun t => c15039 h t _x42 _x34 _x3 _x27 _x29 _x7
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c15046 h t _x42 _x34 _x3 _x27 _x29 _x7)
  have h10 : ¬ p true 2 6 := fun t => c787 h h3 h6 t _x42 h9 h4
  have h11 : ¬ p true 0 1 := fun t => c515 h _x27 t h3 h4 h9 _x42
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h14 : ¬ p false 3 6 := fun t => c698 h h8 _x3 t h12 h2 h1
  have h15 : ¬ p false 1 6 := fun t => c418 h h8 h13 t h12 h2 h1
  have h16 : ¬ p false 2 3 := fun t => c34 h h8 h13 h5 t h2 h1
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h20 : ¬ p true 0 2 := fun t => c195 h _x27 t h6 h3 h4 h17
  have h21 : ¬ p true 0 4 := fun t => c261 h _x27 t h4 h19 h6 h18
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h21)
  exact c4881 h h23 _x3 h13 h22
theorem c15048 (_x2 : p false 0 2) (_x26 : p true 0 5) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 _x13 _x19 t _x8
  have h1 : ¬ p false 3 6 := fun t => c640 h _x3 _x2 _x13 _x19 _x21 t
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  exact c613 h _x27 _x26 h2 _x30 _x37 h3
theorem c15049 (_x35 : p true 2 5) (_x26 : p true 0 5) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c495 h _x27 _x26 _x35 _x28 _x30 t
  have h1 : ¬ p true 0 4 := fun t => c473 h _x26 t _x30 _x32 _x36 _x35
  exact c13894 h h1 _x24 _x33 _x34 h0 _x40 _x22 _x26 _x36 _x29 _x28
theorem c15050 (_x26 : p true 0 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 5 6 := fun t => c15047 h t _x34 _x3 _x27 _x29 _x7
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 h6 h7 t _x36
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c790 h t h3 h9 h0 h2 h5
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 0 3 := fun t => c243 h _x27 t h7 h6 h12 _x36
  have h14 : ¬ p false 0 2 := fun t => c15048 h t _x26 h5 h2 h0 _x3 _x27 h6 h7 h3
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c195 h _x27 h15 h12 h6 h7 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p true 2 5 := fun t => c15049 h t _x26 h11 h8 h13 _x36 _x22 h1 _x34 _x27 h6 _x29 h12
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c1702 h h13 _x29 h8 h16 t h18 h1 h4)
  have h21 : ¬ p true 4 6 := fun t => c463 h _x26 h15 _x36 t h6 h20
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h23 : ¬ p false 0 5 := fun t => c702 h t _x3 h17 h22 h0 h19
  exact c13930 h _x3 h19 h0 h17 h9 h2 h22 h5 h10 h23 _x7
theorem c15051 (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15047 h t _x34 _x3 _x27 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p true 0 3 := fun t => c243 h _x27 t h6 h5 h8 h9
  have h11 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 h5 h6 t h9
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c670 h t _x3 h12 h4 h3 h1
  have h14 : ¬ p true 0 5 := fun t => c15050 h t h9 _x22 _x34 _x3 _x27 _x29 _x7
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 0 1 := fun t => c34 h h15 t h7 h12 h4 h3
  have h17 : ¬ p false 4 6 := fun t => c672 h h15 _x3 h12 h4 t h1
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p false 0 2 := fun t => c15043 h t h13 h17 h1 h16 _x15 _x17 h15 h3 h4 _x3 h7 _x7
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 3 6 := fun t => c195 h _x27 h20 h8 h5 h6 t
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c1703 h h10 _x29 h11 h21 h14 t h2 h0)
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c1704 h h10 _x29 h11 h21 h14 t h2 h0)
  exact c451 h _x27 h20 h22 h23 h5 h18
theorem c15052 (_x26 : p true 0 5) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15047 h t _x34 _x3 _x27 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 6 := fun t => c14994 h t h1 _x15 _x26 _x3 _x27 h5 h6 h7 h8
  have h10 : ¬ p false 0 2 := fun t => c15048 h t _x26 h1 h3 h4 _x3 _x27 h5 h6 h7
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : ¬ p false 0 5 := fun t => c698 h t _x3 h11 _x15 h4 h3
  have h13 : ¬ p false 1 5 := fun t => c818 h t h7 h11 _x15 h4 h3
  exact c13547 h h4 _x17 h1 h12 _x3 h3 h10 h13 _x15 h7 _x7
theorem c15053 (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : ¬ p true 5 6 := fun t => c15047 h t _x34 _x3 _x27 _x29 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15051 h t _x22 h0 _x34 _x3 _x27 _x29 _x7)
  have h11 : ¬ p false 0 4 := fun t => c696 h t _x3 h0 h2 h10 h5
  have h12 : ¬ p false 1 6 := fun t => c814 h t h8 h0 h4 h5 h10
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : ¬ p true 2 3 := fun t => c261 h _x27 h13 h7 t h9 h14
  have h16 : ¬ p true 0 5 := fun t => c15052 h t h10 h0 _x34 _x3 _x27 _x29 _x7
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c698 h h17 _x3 t h10 h5 h4
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p true 0 2 := fun t => c195 h _x27 t h9 h6 h7 h19
  have h21 : ¬ p true 2 6 := fun t => c151 h h13 _x22 h9 t h19 h7
  exact c1543 h h20 h15 _x34 h21 h16 _x38 h3 h1
theorem c15055 (_x12 : ¬ p false 2 3) (_x26 : p true 0 5) (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : ¬ p false 2 6 := fun t => c15052 h _x26 t h0 _x34 _x3 _x27 _x29 _x7
  have h2 : ¬ p true 0 1 := fun t => c15053 h t _x38 _x34 _x3 _x27 _x29 _x7
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c15047 h t _x34 _x3 _x27 _x29 _x7
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : ¬ p false 0 2 := fun t => c44 h t h3 h8 h0 h5 h12
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c195 h _x27 h14 h10 h9 h11 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c512 h t h3 h8 h16 h7 h5
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p false 1 4 := fun t => c520 h _x3 h3 t h5 h7 h16
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h21 : ¬ p true 1 5 := fun t => c141 h _x26 h18 h11 h20 h10 t
  have h22 : ¬ p true 1 6 := fun t => c207 h _x27 h14 h20 h11 h9 t
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h25 : ¬ p false 4 6 := fun t => c532 h _x3 h3 h23 h5 t h16
  have h26 : ¬ p false 3 4 := fun t => c548 h _x3 h3 h24 h7 h5 t
  exact c1480 h h13 _x7 _x12 h1 h17 h19 h26 h25
theorem c15056 (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 5 := fun t => c34 h t _x1 _x8 _x12 _x13 _x19
  have h1 : ¬ p false 1 5 := fun t => c66 h _x3 _x1 t _x19 _x13 _x12
  exact c13544 h _x13 _x4 _x9 _x12 _x21 h0 _x3 _x19 _x2 h1 _x8 _x7
theorem c15057 (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15047 h t _x34 _x3 _x27 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h10 : ¬ p true 0 1 := fun t => c15053 h t _x38 _x34 _x3 _x27 _x29 _x7
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c44 h t h11 h7 h9 h3 h4
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c195 h _x27 h13 h8 h5 h6 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c520 h _x3 h11 t h3 h1 h15
  have h17 : ¬ p false 0 4 := fun t => c512 h t h11 h7 h15 h1 h3
  have h18 : ¬ p false 2 3 := fun t => c15056 h t h17 h16 h12 h11 h1 h3 h4 _x3 h7 _x7
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 0 5 := fun t => c15055 h h18 t _x38 _x34 _x3 _x27 _x29 _x7
  have h21 : ¬ p true 1 6 := fun t => c207 h _x27 h13 h19 h6 h5 t
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : ¬ p false 2 6 := fun t => c698 h h22 _x3 h15 t h4 h3
  exact c15024 h h23 h24 _x7 h15 h12 h11 h17 h1 h22 h16 h4 _x3 h7
theorem c15058 (_x26 : p true 0 5) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15048 h t _x26 _x21 _x19 _x13 _x3 _x27 _x30 _x37 _x8
  have h1 : ¬ p true 0 2 := fun t => c75 h _x26 t _x28 _x30 _x37 _x38
  exact c2 h h0 h1
theorem c15059 (_x2 : p false 0 2) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c15058 h t _x38 _x21 _x19 _x13 _x3 _x27 _x30 _x37 _x8 _x28
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 _x13 _x19 t _x8
  have h3 : ¬ p false 3 6 := fun t => c640 h _x3 _x2 _x13 _x19 _x21 t
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h6 : ¬ p true 4 6 := fun t => c527 h _x27 _x22 h4 _x38 _x37 t
  have h7 : ¬ p true 2 5 := fun t => c267 h _x27 _x22 _x28 t _x38 h5
  have h8 : ¬ p true 0 4 := fun t => c591 h _x27 t _x30 h4 _x38 h5
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h12 : ¬ p false 3 5 := fun t => c644 h _x3 _x2 _x13 h9 _x21 t
  have h13 : ¬ p false 1 6 := fun t => c216 h _x3 _x2 _x13 h9 t _x8
  have h14 : ¬ p false 1 4 := fun t => c552 h h1 _x3 _x8 t h9 _x21
  have h15 : ¬ p false 2 3 := fun t => c672 h h1 _x3 t _x13 h9 _x21
  have h16 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 h10 _x21 h9 t
  have h17 : ¬ p false 0 1 := fun t => c4881 h h11 _x3 t _x2
  exact c1217 h h17 h14 h2 h13 h15 h16 h12 h3
theorem c15060 (_x22 : p true 0 1) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p true 0 5 := fun t => c15058 h t _x38 h2 h1 _x13 _x3 _x27 _x30 _x37 h0 _x28
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c15059 h t _x22 _x38 h2 h1 _x13 _x3 _x27 _x30 _x37 h0 _x28
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c195 h _x27 h6 _x28 _x30 _x37 t
  have h8 : ¬ p true 2 5 := fun t => c53 h h6 _x22 _x30 _x37 _x38 t
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : ¬ p false 2 6 := fun t => c698 h h4 _x3 h9 t _x13 h1
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c243 h _x27 t _x37 _x30 _x28 h11
  have h13 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 _x30 _x37 t h11
  exact c1703 h h12 _x29 h13 h7 h3 h8 _x40 _x42
theorem c15061 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 _x13 _x19 t _x8
  have h1 : ¬ p false 1 6 := fun t => c428 h _x2 _x1 t _x21 _x19 _x13
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  exact c599 h _x27 h5 _x37 _x38 h3 h4
theorem c15062 (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p true 5 6 := fun t => c15047 h t _x34 _x3 _x27 _x29 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c15057 h t _x34 _x3 _x27 _x29 _x7)
  have h10 : ¬ p true 0 5 := fun t => c15058 h t h9 h8 h6 h4 _x3 _x27 h0 h1 h2 h3
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p true 0 1 := fun t => c15060 h t h9 h7 h5 h4 _x3 _x27 h0 h1 _x29 h3
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c34 h h11 h13 h2 t h4 h6
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p false 0 2 := fun t => c15061 h t h13 h9 h8 h6 h4 _x3 _x27 h1 h2
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c195 h _x27 h17 h3 h0 h1 t
  have h19 : ¬ p true 1 6 := fun t => c207 h _x27 h17 h15 h1 h0 t
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : ¬ p false 2 6 := fun t => c698 h h11 _x3 h20 t h4 h6
  have h23 : ¬ p false 1 4 := fun t => c520 h _x3 h13 t h6 h8 h20
  have h24 : ¬ p false 0 4 := fun t => c512 h t h13 h2 h20 h8 h6
  exact c15024 h h21 h22 _x7 h20 h16 h13 h24 h8 h11 h23 h4 _x3 h2
theorem c15063 (_x22 : p true 0 1) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 h5 h1 h3 t
  have h7 : ¬ p true 4 5 := fun t => c383 h _x27 _x22 h5 h1 t h0
  have h8 : ¬ p true 2 5 := fun t => c395 h _x27 _x22 h2 h1 t h0
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h12 : ¬ p false 0 6 := fun t => c638 h t _x2 _x13 h10 _x17 h9
  have h13 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 _x13 h10 t h4
  have h14 : ¬ p false 0 1 := fun t => c44 h _x2 t h4 _x17 h10 _x13
  have h15 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 h11 h10 t h4
  have h16 : ¬ p false 4 6 := fun t => c652 h _x3 _x2 h11 h10 t h9
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c1374 h h14 _x7 h15 h13 h12 t h16 _x21)
  have h19 : ¬ p true 0 4 := fun t => c475 h _x27 t h1 h5 h17 h0
  have h20 : ¬ p false 0 4 := fun t => c700 h t _x3 h9 h18 h11 h10
  exact c4 h h20 h19
theorem c15064 (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t _x18 _x17 _x14
  have h1 : ¬ p false 2 6 := fun t => c292 h _x2 _x1 _x10 _x17 _x18 t
  exact c15005 h h0 h1 _x10 _x16 _x19 _x4 _x14 _x21 _x2 _x9 _x8
theorem c15065 (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x10 : p false 1 5) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c12560 h _x21 t _x17 _x18 _x15 _x16 _x9 _x4 _x2 _x1 _x8)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1823 h _x4 _x9 _x16 _x19 t _x15 _x18 _x21)
  exact c326 h h1 _x2 _x12 _x17 _x10 h0
theorem c15066 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 0 1 := fun t => c15063 h t _x2 _x17 _x21 _x13 _x3 _x27 _x29 _x7
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c44 h _x2 h6 h3 _x17 t _x13
  have h8 : ¬ p false 0 4 := fun t => c4881 h t _x3 h6 _x2
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h11 : ¬ p true 2 5 := fun t => c467 h _x27 h10 h2 h4 t h0
  have h12 : ¬ p true 1 5 := fun t => c475 h _x27 h10 h1 h4 t h0
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : ¬ p false 1 4 := fun t => c48 h _x3 h6 t _x13 h13 _x17
  have h16 : ¬ p false 3 4 := fun t => c64 h _x2 h6 h14 _x17 t _x13
  have h17 : ¬ p false 3 6 := fun t => c15064 h t h16 h15 h14 h13 h8 h7 h6 _x2 _x17 _x21 h3
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c753 h h2 h4 t h18 h0 h9
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15065 h t h20 h17 h16 h15 h14 h8 h7 h6 _x2 _x17 _x21 h3)
  have h22 : ¬ p false 1 6 := fun t => c300 h _x3 h6 t h21 h13 _x17
  have h23 : ¬ p false 0 6 := fun t => c278 h t h6 h3 _x17 h13 h21
  exact c1824 h h8 h15 h16 h7 h23 h22 h17 _x21
theorem c15067 (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c395 h _x27 _x22 _x30 _x34 t _x42
  have h1 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 _x30 _x37 t _x36
  have h2 : ¬ p true 0 5 := fun t => c397 h t _x22 _x30 _x34 _x36 _x42
  exact c1706 h _x24 _x29 h1 _x39 h2 _x31 h0 _x40
theorem c15068 (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 0 2 := fun t => c15066 h t _x17 _x21 _x13 _x3 _x27 _x29 _x7
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c195 h _x27 h7 h5 h2 h3 t
  have h9 : ¬ p true 4 5 := fun t => c431 h _x27 h7 h5 h2 t h0
  have h10 : ¬ p true 1 5 := fun t => c443 h _x27 h7 h1 h2 t h0
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h14 : ¬ p false 2 6 := fun t => c818 h h13 h4 h11 t _x13 h12
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c243 h _x27 t h3 h2 h5 h15
  have h17 : ¬ p true 0 1 := fun t => c15067 h t h16 h15 h10 h9 h8 h0 h1 _x27 h2 h3 _x29
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c66 h _x3 h18 h13 h12 _x13 t
  have h20 : ¬ p false 4 6 := fun t => c532 h _x3 h18 h13 h12 t h11
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h23 : ¬ p true 1 6 := fun t => c207 h _x27 h7 h21 h3 h2 t
  have h24 : ¬ p true 0 5 := fun t => c433 h t h7 h5 h2 h22 h0
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h27 : ¬ p false 0 4 := fun t => c540 h t h18 h25 h11 _x17 h12
  have h28 : ¬ p false 3 4 := fun t => c538 h h26 h18 h25 h11 t h12
  have h29 : ¬ p false 1 4 := fun t => c578 h h26 _x3 h11 h25 t h12
  exact c1480 h h6 _x7 h19 h14 h27 h29 h28 h20
theorem c15069 (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p false 3 5 := fun t => c15068 h t _x21 _x13 _x3 _x27 _x29 _x7
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c787 h h1 h4 t h5 h7 h2
  have h9 : ¬ p true 1 6 := fun t => c755 h t h4 h0 h2 h7 h5
  have h10 : ¬ p true 0 2 := fun t => c635 h _x27 t h0 h2 h7 h5
  have h11 : ¬ p true 0 1 := fun t => c515 h _x27 t h1 h2 h7 h5
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h14 : ¬ p false 0 4 := fun t => c232 h t _x3 h3 h13 h12 _x13
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c467 h _x27 h15 h1 h4 t h5
  have h17 : ¬ p true 2 3 := fun t => c707 h _x27 h15 h0 t h7 h5
  have h18 : ¬ p true 1 5 := fun t => c475 h _x27 h15 h0 h4 t h5
  exact c1199 h h11 _x29 h18 h9 h10 h17 h16 h8
theorem c15070 (_x42 : p true 5 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 4 5 := fun t => c383 h _x27 _x22 _x28 _x34 t _x42
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c640 h _x3 t _x13 h4 _x21 h1
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 1 5 := fun t => c443 h _x27 h6 _x34 _x30 t _x42
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c818 h h8 h2 h1 t _x13 h4
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c243 h _x27 t _x37 _x30 _x28 h10
  exact c15067 h _x22 h11 h10 h7 h3 h0 _x42 _x34 _x27 _x30 _x37 _x29
theorem c15071 (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x22 : p true 0 1) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h3 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 h1 h2 h0 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h6 : ¬ p false 4 5 := fun t => c640 h _x3 _x2 _x13 t h5 h4
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h9 : ¬ p true 5 6 := fun t => c15070 h t _x22 h5 _x13 h2 _x3 _x27 h8 h0 _x29 h1
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : ¬ p true 2 5 := fun t => c387 h _x27 _x22 h1 t h7 h11
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 h13 h5 t h10
  have h15 : ¬ p false 0 1 := fun t => c284 h _x2 t h10 h4 h5 h13
  have h16 : ¬ p false 0 4 := fun t => c704 h t _x3 h4 h5 h13 _x13
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : ¬ p true 0 5 := fun t => c501 h _x27 t h7 h2 h1 h17
  have h20 : ¬ p true 2 6 := fun t => c15016 h t h3 _x22 h18 h9 h19 h7 _x27 h8 h0 _x29 h1
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h23 : ¬ p false 3 4 := fun t => c684 h h21 _x3 t _x13 h22 h5
  have h24 : ¬ p false 1 5 := fun t => c342 h h21 _x2 h22 h4 h10 t
  exact c1273 h h15 _x7 h24 h14 h16 h23 h6 _x20
theorem c15072 (_x2 : p false 0 2) (_x22 : p true 0 1) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h5 : ¬ p true 5 6 := fun t => c15070 h t _x22 h4 _x13 h3 _x3 _x27 h2 h1 _x29 h0
  have h6 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 h0 h3 h1 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c640 h _x3 _x2 _x13 t h4 h7
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c15071 h t _x2 _x22 _x13 _x3 _x27 _x29 _x7)
  have h11 : ¬ p false 3 5 := fun t => c644 h _x3 _x2 _x13 h10 h4 t
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c27 h t _x22 h0 h3 h1 h12
  exact c15028 h _x22 h12 h5 h13 h9 _x13 _x3 _x27 h2 h1 _x29 h0
theorem c15073 (_x36 : p true 2 6) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h1 : ¬ p true 1 5 := fun t => c411 h _x27 _x22 t _x40 _x34 _x36
  have h2 : ¬ p true 0 3 := fun t => c243 h _x27 t _x37 _x30 _x28 _x36
  have h3 : ¬ p true 0 5 := fun t => c499 h _x27 t _x40 _x30 _x28 _x36
  have h4 : ¬ p true 2 5 := fun t => c399 h _x27 _x22 _x30 _x40 t _x36
  have h5 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 _x30 _x37 t _x36
  exact c1705 h h2 _x29 h5 h0 h3 h1 h4 _x42
theorem c15074 (_x26 : p true 0 5) (_x38 : ¬ p true 3 5) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p true 5 6 := fun t => c15070 h t _x22 _x21 _x13 _x34 _x3 _x27 _x30 _x37 _x29 _x28
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 2 6 := fun t => c15073 h t h3 h2 _x22 _x34 _x27 _x30 _x37 _x29 _x28
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c816 h t h0 h1 _x21 h5 _x13
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p true 1 6 := fun t => c501 h _x27 _x26 h3 _x34 _x28 t
  have h9 : ¬ p true 2 3 := fun t => c23 h _x26 _x22 _x28 t _x37 h3
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : ¬ p true 2 5 := fun t => c14997 h t h8 h9 _x38 h2 h4 _x26 _x27 _x30 _x37 _x29 _x28
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p false 0 1 := fun t => c300 h _x3 t h10 h5 h12 h1
  have h14 : ¬ p false 4 6 := fun t => c810 h h10 h0 h1 h12 _x13 t
  have h15 : ¬ p false 3 4 := fun t => c802 h h10 h0 t _x13 h12 _x21
  have h16 : ¬ p false 0 5 := fun t => c352 h t _x3 h0 h10 h5 h12
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c1023 h h13 _x2 h16 t h6 h15 _x19 h14)
  have h19 : ¬ p true 1 5 := fun t => c435 h _x27 h7 _x28 t h3 h17
  have h20 : ¬ p false 1 5 := fun t => c350 h h18 _x3 h0 t h12 h5
  exact c10 h h20 h19
theorem c15075 (_x38 : ¬ p true 3 5) (_x19 : ¬ p false 4 5) (_x22 : p true 0 1) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h5 : ¬ p true 5 6 := fun t => c15070 h t _x22 h4 _x13 h3 _x3 _x27 h2 h1 _x29 h0
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 2 6 := fun t => c15073 h t h6 h5 _x22 h3 _x27 h2 h1 _x29 h0
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c15072 h t _x22 _x13 _x3 _x27 _x29 _x7
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 h0 h3 h1 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h15 : ¬ p false 1 4 := fun t => c816 h t h13 h14 h4 h8 _x13
  have h16 : ¬ p true 0 5 := fun t => c15074 h t _x38 _x19 h9 _x22 h4 _x13 h3 _x3 _x27 h2 h1 _x29 h0
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c15017 h t h8 h12 h14 h4 h17 h15 _x13 _x3 _x7
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 h0 t h1 h19
  have h21 : ¬ p true 2 5 := fun t => c387 h _x27 _x22 h0 t h6 h19
  have h22 : ¬ p true 1 5 := fun t => c435 h _x27 h10 h0 t h6 h19
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c1705 h t _x29 h20 h11 h16 h22 h21 h5)
  have h25 : ¬ p false 1 6 := fun t => c352 h h17 _x3 h13 t h8 h23
  have h26 : ¬ p true 1 6 := fun t => c245 h _x27 h24 h1 h3 h0 t
  exact c11 h h25 h26
theorem c15076 (_x19 : ¬ p false 4 5) (_x22 : p true 0 1) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h5 : ¬ p true 5 6 := fun t => c15070 h t _x22 h4 _x13 h3 _x3 _x27 h2 h1 _x29 h0
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c15075 h t _x19 _x22 _x13 _x3 _x27 _x29 _x7)
  have h8 : ¬ p true 0 5 := fun t => c27 h t _x22 h0 h3 h1 h7
  exact c15028 h _x22 h7 h5 h8 h6 _x13 _x3 _x27 h2 h1 _x29 h0
theorem c15077 (_x15 : p false 2 6) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c818 h t _x8 _x18 _x15 _x13 _x19
  have h1 : ¬ p false 0 5 := fun t => c698 h t _x3 _x18 _x15 _x13 _x19
  have h2 : ¬ p false 1 6 := fun t => c814 h t _x8 _x17 _x19 _x13 _x15
  have h3 : ¬ p false 0 6 := fun t => c694 h t _x3 _x17 _x19 _x13 _x15
  have h4 : ¬ p false 1 4 := fun t => c816 h t _x8 _x17 _x21 _x15 _x13
  have h5 : ¬ p false 0 4 := fun t => c696 h t _x3 _x17 _x21 _x15 _x13
  exact c868 h _x2 h5 h1 h3 _x7 h4 h0 h2
theorem c15078 (_x26 : p true 0 5) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c493 h _x27 _x26 t _x30 _x34 _x36
  have h1 : ¬ p true 2 5 := fun t => c497 h _x27 _x26 t _x34 _x30 _x32
  exact c1702 h _x24 _x29 _x33 _x39 h0 h1 _x40 _x42
theorem c15079 (_x36 : p true 2 6) (_x19 : p false 4 5) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 0 3 := fun t => c243 h _x27 t _x37 _x30 _x28 _x36
  have h4 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 _x30 _x37 t _x36
  have h5 : ¬ p true 4 5 := fun t => c15073 h _x36 t _x42 _x22 _x34 _x27 _x30 _x37 _x29 _x28
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : ¬ p false 1 6 := fun t => c790 h t h2 h6 _x13 _x19 _x21
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c15078 h t h8 h5 h4 h3 _x36 _x42 h0 _x34 _x27 _x30 _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c1703 h h3 _x29 h4 h0 h9 t h5 _x42)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c1704 h h3 _x29 h4 h0 h9 t h5 _x42)
  have h13 : ¬ p false 0 4 := fun t => c708 h h10 t _x13 h6 h1 _x21
  have h14 : ¬ p true 0 4 := fun t => c479 h _x27 t _x34 h11 h12 h8
  exact c4 h h13 h14
theorem c15080 (_x22 : p true 0 1) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 h5 h1 h3 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c15070 h t _x22 h0 _x13 h1 _x3 _x27 h2 h3 _x29 h5
  have h9 : ¬ p false 0 2 := fun t => c15072 h t _x22 _x13 _x3 _x27 _x29 _x7
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c15076 h t _x22 _x13 _x3 _x27 _x29 _x7)
  have h12 : ¬ p true 2 6 := fun t => c15079 h t h11 h8 _x22 h0 _x13 h1 _x27 h2 h3 _x29 h5
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c818 h t h4 h7 h13 _x13 h11
  have h15 : ¬ p false 3 5 := fun t => c15077 h h13 t h11 h9 h7 h0 _x13 _x3 h4 _x7
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  exact c65 h h10 _x22 h16 h17 h3 h1
theorem c15081 (_x40 : p true 4 5) (_x42 : p true 5 6) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c15080 h t _x13 _x3 _x27 _x29 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 0 2 := fun t => c431 h _x27 t h7 h4 _x40 _x42
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c4881 h t _x3 h1 h9
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c467 h _x27 h11 h4 h7 t _x42
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c336 h _x3 h9 h13 h2 t h6
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c501 h _x27 t _x40 h3 h7 h15
  have h17 : ¬ p true 3 5 := fun t => c755 h h15 h7 h3 h5 t _x42
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h20 : ¬ p false 1 4 := fun t => c14986 h _x42 h18 t _x40 _x13 _x3 _x27 h4 h5 h6 h7
  exact c15020 h h9 h1 h19 h2 h18 h20 _x40 _x13 _x3 _x27 _x29 _x7
theorem c15082 (_x2 : p false 0 2) (_x19 : p false 4 5) (_x8 : p false 1 3) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 3 5 := fun t => c15061 h _x2 _x1 t _x21 _x19 _x13 _x3 _x27 _x37 _x8
  have h1 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 _x8 t _x19 _x13
  exact c17 h h1 h0
theorem c15083 (_x42 : p true 5 6) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c15080 h t _x13 _x3 _x27 _x29 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 4 5 := fun t => c15081 h t _x42 _x13 _x3 _x27 _x29 _x7
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c15082 h t h9 h6 h2 h1 _x13 _x3 _x27 h5
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c195 h _x27 h11 h7 h4 h5 t
  have h13 : ¬ p true 3 5 := fun t => c635 h _x27 h11 h3 h5 t _x42
  have h14 : ¬ p true 1 5 := fun t => c443 h _x27 h11 h3 h4 t _x42
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h18 : ¬ p false 1 4 := fun t => c520 h _x3 h1 t h9 h2 h15
  have h19 : ¬ p false 0 4 := fun t => c512 h t h1 h6 h15 h2 h9
  have h20 : ¬ p false 2 6 := fun t => c15077 h t h16 h9 h10 h15 h2 _x13 _x3 h6 _x7
  have h21 : ¬ p false 2 3 := fun t => c66 h _x3 h1 h17 h9 _x13 t
  have h22 : ¬ p false 4 6 := fun t => c532 h _x3 h1 h17 h9 t h15
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c1480 h h10 _x7 h21 h20 h19 h18 t h22)
  have h25 : ¬ p true 2 5 := fun t => c467 h _x27 h23 h4 h7 t _x42
  have h26 : ¬ p false 2 5 := fun t => c60 h _x3 h1 h17 t _x13 h24
  exact c14 h h26 h25
theorem c15084 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c15080 h t _x13 _x3 _x27 _x29 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 2 6 := fun t => c280 h _x2 h1 h4 _x17 h2 t
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c499 h _x27 t _x40 h3 h5 h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c90 h h9 _x2 _x13 t h4 _x17
  exact c15020 h _x2 h1 _x17 h2 h9 h10 _x40 _x13 _x3 _x27 _x29 _x7
theorem c15085 (_x36 : p true 2 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 _x34 _x36
  exact c15031 h _x36 _x38 _x42 h0 _x40 _x13 _x3 _x27 _x30 _x37 _x29 _x28
theorem c15086 (_x2 : p false 0 2) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15083 h t _x13 _x3 _x27 _x29 _x7
  have h1 : ¬ p true 0 1 := fun t => c15080 h t _x13 _x3 _x27 _x29 _x7
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 4 := fun t => c4881 h t _x3 h2 _x2
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p false 3 5 := fun t => c15084 h t _x2 _x40 _x13 _x3 _x27 _x29 _x7
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c15085 h t h12 _x40 h0 _x13 h4 _x3 _x27 h5 h6 _x29 h8
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 h14 h3 t h7
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c127 h h10 t h12 h16 h8 h4
  have h18 : ¬ p true 1 6 := fun t => c599 h _x27 h10 h6 h12 h16 t
  have h19 : ¬ p true 0 2 := fun t => c79 h h10 t h8 h16 h12 h6
  have h20 : ¬ p true 3 6 := fun t => c591 h _x27 h10 h5 h16 h12 t
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c1155 h h1 h19 h17 t h18 h13 h20 h0)
  have h23 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t h21 h7
  have h24 : ¬ p true 4 6 := fun t => c491 h _x27 h22 h16 h8 h4 t
  exact c20 h h23 h24
theorem c15087 (_x31 : p true 1 5) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 _x31 _x28 _x36
  have h1 : ¬ p true 4 6 := fun t => c435 h _x27 _x23 _x28 _x31 _x40 t
  have h2 : ¬ p true 1 6 := fun t => c447 h _x27 _x23 _x34 _x40 _x31 t
  exact c1143 h _x22 _x24 h0 _x26 h2 _x39 h1 _x42
theorem c15088 (_x4 : p false 0 4) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 1 4 := fun t => c14920 h _x17 _x27 _x40 h1 _x4 h0 _x3 t h2 h3 h4
  exact c15013 h _x4 _x17 h0 _x5 h5 _x13 _x3 _x27 _x29 _x7
theorem c15089 (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 0 2 := fun t => c15086 h t h3 _x13 _x3 _x27 _x29 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c195 h _x27 h5 h1 h0 h2 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c15083 h t _x13 _x3 _x27 _x29 _x7
  have h9 : ¬ p true 0 1 := fun t => c15080 h t _x13 _x3 _x27 _x29 _x7
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h14 : ¬ p true 0 3 := fun t => c243 h _x27 t h2 h0 h1 h13
  have h15 : ¬ p true 0 5 := fun t => c499 h _x27 t h3 h0 h1 h13
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p true 1 5 := fun t => c15087 h t h15 h14 h13 h6 h5 h3 h8 h9 h12 _x27 h1
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 0 4 := fun t => c15088 h t h16 _x17 h3 _x13 _x3 _x27 _x29 _x7
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c15025 h _x15 h4 h10 h19 h8 h15 t h3 _x13 _x3 _x27 _x29 _x7)
  have h21 : ¬ p false 2 3 := fun t => c828 h h18 h20 _x13 t h7 h11
  have h22 : ¬ p false 3 4 := fun t => c516 h h16 h10 h20 t h7 h11
  exact c10301 h h18 _x19 _x3 h4 h22 _x15 h20 h11 h7 _x7 h21 h16
theorem c15090 (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 1 6 := fun t => c501 h _x27 _x26 h0 _x34 h1 t
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p false 2 5 := fun t => c300 h _x3 _x1 h3 _x15 t _x17
  have h5 : ¬ p false 3 4 := fun t => c180 h _x3 _x1 h3 _x15 _x13 t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c1486 h _x2 _x7 t h4 _x4 _x9 h5 _x19)
  have h8 : ¬ p true 4 6 := fun t => c495 h _x27 _x26 h6 h1 _x30 t
  have h9 : ¬ p false 4 6 := fun t => c186 h _x3 _x1 h3 t _x13 h7
  exact c20 h h9 h8
theorem c15091 (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 0 2 := fun t => c15086 h t h3 _x13 _x3 _x27 _x29 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c195 h _x27 h5 h1 h0 h2 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c15080 h t _x13 _x3 _x27 _x29 _x7
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15089 h t _x17 _x19 _x13 _x3 _x27 _x29 _x7)
  have h14 : ¬ p false 0 4 := fun t => c162 h t h9 h12 h7 h13 _x13
  have h15 : ¬ p false 1 4 := fun t => c816 h t h12 _x17 h10 h13 _x13
  have h16 : ¬ p true 0 5 := fun t => c15090 h t h15 h14 h13 _x17 h4 _x19 h9 _x13 h11 _x3 _x27 h0 _x7
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c684 h h17 _x3 t _x13 h13 h10
  have h19 : ¬ p false 2 3 := fun t => c276 h h17 h9 h12 t h13 h10
  have h20 : ¬ p false 2 5 := fun t => c282 h h17 h9 h12 h7 h13 t
  exact c1486 h h4 _x7 h19 h20 h14 h15 h18 _x19
theorem c15092 (_x19 : ¬ p false 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15083 h t _x13 _x3 _x27 _x29 _x7
  have h1 : ¬ p true 0 1 := fun t => c15080 h t _x13 _x3 _x27 _x29 _x7
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 0 2 := fun t => c15086 h t h9 _x13 _x3 _x27 _x29 _x7
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c195 h _x27 h11 h8 h5 h6 t
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c15091 h t _x19 _x13 _x3 _x27 _x29 _x7
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c15085 h t h15 h9 h0 _x13 h4 _x3 _x27 h5 h6 _x29 h8
  have h17 : ¬ p true 0 5 := fun t => c75 h t h11 h8 h5 h6 h15
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h20 : ¬ p false 0 4 := fun t => c162 h t h2 h7 h13 h18 _x13
  have h21 : ¬ p false 1 4 := fun t => c168 h _x3 h2 t _x13 h18 h13
  have h22 : ¬ p false 3 4 := fun t => c684 h h19 _x3 t _x13 h18 h3
  have h23 : ¬ p false 2 3 := fun t => c276 h h19 h2 h7 t h18 h3
  have h24 : ¬ p false 2 5 := fun t => c282 h h19 h2 h7 h13 h18 t
  exact c1486 h h10 _x7 h23 h24 h20 h21 h22 _x19
theorem c15093 (_x17 : p false 3 5) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c548 h _x3 _x1 _x11 _x21 _x19 t
  have h1 : ¬ p false 0 4 := fun t => c512 h t _x1 _x8 _x18 _x21 _x19
  have h2 : ¬ p false 1 4 := fun t => c520 h _x3 _x1 t _x19 _x21 _x18
  have h3 : ¬ p false 2 3 := fun t => c15056 h t h1 h2 _x2 _x1 _x21 _x19 _x13 _x3 _x8 _x7
  have h4 : ¬ p false 2 6 := fun t => c15077 h t _x17 _x19 _x2 _x18 _x21 _x13 _x3 _x8 _x7
  have h5 : ¬ p false 4 6 := fun t => c544 h _x3 _x1 _x11 t _x19 _x17
  exact c1480 h _x2 _x7 h3 h4 h1 h2 h0 h5
theorem c15094 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c15069 h t _x13 _x3 _x27 _x29 _x7)
  have h5 : ¬ p true 0 1 := fun t => c15080 h t _x13 _x3 _x27 _x29 _x7
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c15092 h t _x13 _x3 _x27 _x29 _x7)
  have h8 : ¬ p false 0 2 := fun t => c15082 h t h7 h2 h4 h6 _x13 _x3 _x27 h1
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c195 h _x27 h9 h3 h0 h1 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c520 h _x3 h6 t h7 h4 h11
  have h13 : ¬ p false 0 4 := fun t => c512 h t h6 h2 h11 h4 h7
  have h14 : ¬ p false 2 3 := fun t => c15056 h t h13 h12 h8 h6 h4 h7 _x13 _x3 h2 _x7
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c207 h _x27 h9 h15 h1 h0 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 3 5 := fun t => c15093 h t h17 h11 h8 h7 h6 h4 _x13 _x3 h2 _x7
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h20 : ¬ p true 0 5 := fun t => c15058 h t h19 h4 h7 _x13 _x3 _x27 h0 h1 h2 h3
  have h21 : ¬ p false 2 6 := fun t => c7895 h h17 t h6 h7 h1 h4 h3 _x13 h0 h19
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  exact c15024 h h17 h21 _x7 h11 h8 h6 h13 h4 h22 h12 _x13 _x3 h2
theorem c15095 (_x18 : p false 3 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : ¬ p false 1 6 := fun t => c332 h _x3 _x2 _x14 _x10 t _x18
  have h2 : ¬ p false 0 6 := fun t => c330 h t _x2 _x14 _x10 _x8 _x18
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c14870 h _x18 h2 _x14 h1 t _x5 _x19 _x2 _x12 h0 _x13 _x1 _x10 _x8)
  exact c14306 h _x2 _x18 h1 _x14 _x1 _x3 _x13 _x21 _x10 _x15 h3 _x8
theorem c15096 (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : ¬ p false 3 4 := fun t => c52 h _x2 _x1 _x9 t _x17 _x14
  have h2 : ¬ p false 4 6 := fun t => c14868 h t _x2 _x12 h0 _x13 _x1 _x10 _x27 _x17 _x34 _x3 _x9 _x37
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c1817 h h0 _x13 h1 _x19 t _x15 _x18 _x21)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c1818 h h0 _x13 h1 _x19 t _x15 _x18 _x21)
  exact c13229 h _x5 _x10 _x2 h3 _x19 h0 h4 h2 _x12 _x1 _x14 _x13
theorem c15097 (_x12 : p false 2 3) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 h2 h1
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c4881 h t _x3 h4 _x2
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 1 5 := fun t => c475 h _x27 h6 _x34 _x28 t h1
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c15095 h t _x12 _x5 _x15 h8 _x14 _x2 h4 _x21 _x19 _x13 _x3 _x8
  have h10 : ¬ p false 1 4 := fun t => c15096 h t h9 _x12 _x5 _x15 _x17 h8 _x14 _x2 h4 _x21 _x19 _x13 _x34 _x3 _x27 _x37
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c1828 h h5 h10 _x13 _x19 t _x15 h9 _x21)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c12539 h h9 _x15 t _x17 h0 h10 _x21 _x12 h5 _x2 h8 h4 _x28 _x8)
  exact c326 h h11 _x2 _x12 _x17 h8 h12
theorem c15098 (_x33 : p true 2 3) (_x10 : p false 1 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c467 h _x27 _x25 _x30 _x28 t _x42
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 _x30 _x40 _x42
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c753 h _x30 _x28 _x33 t _x42 _x40
  have h5 : ¬ p true 1 6 := fun t => c261 h _x27 _x25 _x37 _x33 _x28 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  exact c332 h _x3 h3 h1 _x10 h7 h6
theorem c15099 (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 h0 h1
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 _x30 h0 h1
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c4881 h t _x3 h3 h5
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c475 h _x27 h7 _x34 _x28 t h1
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p true 2 3 := fun t => c15098 h t h9 h7 h1 h0 _x3 _x27 _x30 _x37 _x28
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p true 2 5 := fun t => c467 h _x27 h7 _x30 _x28 t h1
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h15 : ¬ p false 0 5 := fun t => c15097 h h11 t _x15 _x17 h13 h5 _x21 _x19 _x13 _x34 _x3 _x27 _x37 _x8 _x28
  have h16 : ¬ p true 0 5 := fun t => c499 h _x27 t h0 _x30 _x28 h14
  exact c5 h h15 h16
theorem c15100 (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 h1 h0
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 _x30 h1 h0
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c4881 h t _x3 h3 h5
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c475 h _x27 h7 _x34 _x28 t h0
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p true 2 5 := fun t => c467 h _x27 h7 _x30 _x28 t h0
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15099 h t _x17 _x21 _x19 _x13 _x34 _x3 _x27 _x30 _x37 _x8 _x28)
  have h13 : ¬ p false 3 6 := fun t => c292 h h5 h3 h9 _x17 t h12
  have h14 : ¬ p false 1 6 := fun t => c300 h _x3 h3 t h12 h11 _x17
  have h15 : ¬ p false 0 6 := fun t => c278 h t h3 _x8 _x17 h11 h12
  have h16 : ¬ p false 3 4 := fun t => c13660 h h5 h14 h13 h11 _x19 h9 _x3 h3 h12 t _x8
  exact c1819 h h6 _x13 h16 _x19 h15 h14 h13 _x21
theorem c15101 (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 h0 h2
  have h4 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 _x30 h0 h2
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h7 : ¬ p false 0 4 := fun t => c4881 h t _x3 h5 h6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c467 h _x27 h8 _x30 _x28 t h2
  have h10 : ¬ p true 1 5 := fun t => c475 h _x27 h8 _x34 _x28 t h2
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p true 2 3 := fun t => c15098 h t h11 h8 h2 h0 _x3 _x27 _x30 _x37 _x28
  have h13 : ¬ p false 3 5 := fun t => c15100 h t _x21 _x19 _x13 _x34 _x3 _x27 _x30 _x37 h1 _x28
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c787 h _x30 _x28 t h2 h14 _x37
  have h16 : ¬ p true 1 6 := fun t => c755 h t _x28 _x34 _x37 h14 h2
  exact c1199 h h3 _x29 h10 h16 h4 h12 h9 h15
theorem c15102 (_x42 : p true 5 6) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 h0 _x42
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 h2 _x2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 2 5 := fun t => c467 h _x27 h4 _x30 _x28 t _x42
  have h6 : ¬ p true 1 5 := fun t => c475 h _x27 h4 _x34 _x28 t _x42
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h9 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 h7 _x21 t _x8
  have h10 : ¬ p false 3 6 := fun t => c284 h _x2 h2 _x8 t _x21 h7
  have h11 : ¬ p true 2 3 := fun t => c15098 h t h8 h4 _x42 h0 _x3 _x27 _x30 _x37 _x28
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c274 h t h2 _x8 h12 h7 _x21
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c1821 h h3 _x13 t _x19 h13 h9 _x15 h10)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c1831 h h3 t _x13 _x19 h13 h9 _x15 h10)
  exact c52 h _x2 h2 h15 h14 _x17 h7
theorem c15103 (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c524 h _x3 _x1 _x9 t _x21 _x17
  have h1 : ¬ p false 3 4 := fun t => c516 h _x5 _x1 _x9 t _x18 _x21
  exact c6864 h _x12 _x14 h0 _x7 _x19 h1 _x4 _x5 _x18 _x8 _x10
theorem c15104 (_x18 : p false 3 6) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c483 h _x27 h4 h1 t h2 h0
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p false 2 5 := fun t => c284 h _x2 _x1 _x8 _x18 _x21 t
  have h8 : ¬ p false 2 3 := fun t => c296 h _x2 _x1 h6 _x21 _x18 t
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h10 : ¬ p true 1 6 := fun t => c485 h _x27 h4 h1 h9 h2 t
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c15103 h t h8 h7 _x18 h6 h3 _x1 _x5 _x17 _x21 _x19 _x3 _x8 _x7
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c15019 h h11 t _x19 _x15 _x2 h3 _x21 _x5 h12 _x3 _x8 _x7)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c1464 h _x7 h8 h7 _x15 h3 h12 _x19 t)
  exact c504 h _x5 _x1 _x8 h13 h14 _x21
theorem c15105 (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h4 h3 _x3 _x27 h2 h1 _x29 h0)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p true 0 3 := fun t => c243 h _x27 t h1 h2 h0 h8
  have h10 : ¬ p true 0 5 := fun t => c499 h _x27 t h6 h2 h0 h8
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p true 5 6 := fun t => c15102 h t _x15 _x17 _x2 h5 _x19 h4 h3 _x3 _x27 h2 h1 h7 h0
  have h13 : ¬ p true 0 1 := fun t => c15073 h h8 h6 h12 t h3 _x27 h2 h1 _x29 h0
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c4881 h t _x3 h14 _x2
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c483 h _x27 h16 h6 t h0 h8
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c15104 h t h14 h11 _x15 _x17 _x2 h5 _x19 _x3 _x27 h7 _x7
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c251 h _x27 h16 h2 h0 t h20
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : ¬ p false 1 6 := fun t => c308 h _x2 h14 t h5 _x17 h22
  have h24 : ¬ p false 0 6 := fun t => c322 h t _x2 h22 h7 h18 h5
  have h25 : ¬ p false 1 4 := fun t => c14965 h h23 h15 _x17 h22 h10 h6 h14 _x27 h16 h12 h9 t h1 _x29 h0
  exact c1831 h h15 h25 h4 _x19 h24 h23 _x15 h19
theorem c15106 (_x26 : p true 0 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c411 h _x27 _x22 _x31 _x40 _x34 t
  have h1 : ¬ p true 5 6 := fun t => c383 h _x27 _x22 _x28 _x34 _x40 t
  have h2 : ¬ p true 1 6 := fun t => c501 h _x27 _x26 _x40 _x34 _x28 t
  have h3 : ¬ p true 3 5 := fun t => c27 h _x26 _x22 _x28 _x34 _x37 t
  have h4 : ¬ p true 2 3 := fun t => c23 h _x26 _x22 _x28 t _x37 _x40
  have h5 : ¬ p true 4 6 := fun t => c491 h _x27 _x26 _x31 _x28 _x34 t
  have h6 : ¬ p true 0 3 := fun t => c125 h _x26 t _x37 _x34 _x28 _x31
  exact c1752 h h6 _x29 h4 h3 h2 h0 h5 h1
theorem c15107 (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c143 h _x27 _x22 _x28 _x33 _x37 t
  have h1 : ¬ p true 0 4 := fun t => c261 h _x27 t _x37 _x33 _x28 _x32
  exact c1137 h _x23 _x24 h1 _x26 _x36 _x39 h0 _x42
theorem c15108 (_x4 : p false 0 4) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c628 h _x4 _x2 _x12 _x17 _x21 t
  exact c11945 h _x21 _x2 _x10 _x19 _x12 h0 _x15 _x4 _x1 _x7 _x13 _x5
theorem c15109 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h4 h3 _x3 _x27 h2 h1 _x29 h0)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15105 h t _x17 _x2 _x19 _x3 _x27 _x29 _x7)
  have h9 : ¬ p false 0 1 := fun t => c280 h _x2 t h7 _x17 h5 h8
  have h10 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 h8 h5 t h7
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : ¬ p true 3 6 := fun t => c147 h _x27 h11 h0 h3 h1 t
  have h14 : ¬ p true 5 6 := fun t => c383 h _x27 h11 h0 h3 h6 t
  have h15 : ¬ p true 2 6 := fun t => c411 h _x27 h11 h12 h6 h3 t
  have h16 : ¬ p true 0 5 := fun t => c15106 h t h12 h11 h6 h3 _x27 h1 _x29 h0
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c338 h h17 _x2 h8 t h7 _x17
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c245 h _x27 t h1 h3 h0 h19
  have h21 : ¬ p true 0 2 := fun t => c447 h _x27 t h3 h6 h12 h19
  have h22 : ¬ p true 2 3 := fun t => c15107 h t h21 h20 h19 h16 h15 h14 h13 h11 _x27 h1 h0
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 0 4 := fun t => c15108 h t h23 h17 h10 h9 h8 _x17 _x2 h5 _x19 h4 _x7
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c1276 h h9 _x7 h10 h18 h24 h4 t _x19)
  exact c6874 h h23 _x2 h24 _x7 h7 h4 h17 h10 h25 h8 _x19 h5
theorem c15110 (_x36 : p true 2 6) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 5 6 := fun t => c787 h _x30 _x28 _x36 t _x38 _x37
  have h2 : ¬ p true 3 6 := fun t => c781 h _x30 _x28 _x36 t _x38 _x40
  have h3 : ¬ p true 0 1 := fun t => c15073 h _x36 _x40 h1 t _x34 _x27 _x30 _x37 _x29 _x28
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h6 : ¬ p false 2 5 := fun t => c284 h _x2 h5 h0 h4 _x21 t
  have h7 : ¬ p false 0 4 := fun t => c4881 h t _x3 h5 _x2
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  exact c719 h _x27 h9 _x37 _x38 h8 _x36
theorem c15111 (_x42 : p true 5 6) (_x31 : p true 1 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 _x40 _x42
  have h1 : ¬ p true 0 4 := fun t => c475 h _x27 t _x34 _x28 _x31 _x42
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  exact c4881 h h3 _x3 h2 _x2
theorem c15112 (_x22 : p true 0 1) (_x42 : ¬ p true 5 6) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h1 : ¬ p true 0 5 := fun t => c27 h t _x22 _x28 _x34 _x37 _x38
  have h2 : ¬ p true 0 3 := fun t => c29 h t _x22 _x28 _x34 _x40 _x38
  have h3 : ¬ p true 0 4 := fun t => c15027 h t _x22 _x38 _x42 h1 _x40 _x3 _x27 _x30 _x37 _x29 _x28
  have h4 : ¬ p true 4 6 := fun t => c527 h _x27 _x22 _x31 _x38 _x37 t
  have h5 : ¬ p true 0 2 := fun t => c65 h t _x22 _x31 _x38 _x37 _x34
  exact c1137 h h5 h2 h3 h1 _x36 h0 h4 _x42
theorem c15113 (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h4 h3 _x3 _x27 h2 h1 _x29 h0)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 3 5 := fun t => c15109 h t _x2 _x19 _x3 _x27 _x29 _x7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c15110 h t h9 _x2 h5 h6 h3 _x3 _x27 h2 h1 _x29 h0
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 h11 h5 t h7
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c15111 h t h13 _x2 h6 h3 _x3 _x27 h0
  have h15 : ¬ p true 0 1 := fun t => c15112 h t h14 h13 h10 h9 h6 h3 _x3 _x27 h2 h1 _x29 h0
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c4881 h t _x3 h16 _x2
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c127 h h18 t h9 h13 h0 h3
  have h20 : ¬ p true 0 2 := fun t => c79 h h18 t h0 h13 h9 h1
  have h21 : ¬ p true 1 6 := fun t => c599 h _x27 h18 h1 h9 h13 t
  have h22 : ¬ p true 3 6 := fun t => c591 h _x27 h18 h2 h13 h9 t
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c1155 h h15 h20 h19 t h21 h10 h22 h14)
  have h25 : ¬ p false 2 5 := fun t => c336 h _x3 _x2 t h5 h23 h7
  have h26 : ¬ p true 2 3 := fun t => c141 h h24 h18 h1 t h0 h13
  have h27 : ¬ p true 4 6 := fun t => c491 h _x27 h24 h13 h0 h3 t
  have h28 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h26)
  have h29 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h27)
  have h30 : ¬ p false 0 5 := fun t => c324 h t _x2 h28 h7 h23 h5
  have h31 : ¬ p false 3 4 := fun t => c160 h _x2 h16 h7 t h29 h11
  have h32 : ¬ p false 1 4 := fun t => c14933 h _x2 h29 h16 h9 _x27 h18 h5 _x3 t h1 h7
  exact c1786 h h17 h32 h4 h31 h30 h12 h25 h8
theorem c15114 (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c455 h _x27 _x23 t _x40 _x30 _x32
  have h1 : ¬ p true 2 3 := fun t => c207 h _x27 _x23 t _x37 _x30 _x32
  exact c1705 h _x24 _x29 h1 _x39 _x26 _x31 h0 _x42
theorem c15115 (_x4 : p false 0 4) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 2 := fun t => c15113 h t _x19 _x3 _x27 _x29 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 3 6 := fun t => c195 h _x27 h4 h5 h1 h0 t
  have h7 : ¬ p true 5 6 := fun t => c431 h _x27 h4 h5 h1 h2 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p true 0 3 := fun t => c243 h _x27 t h0 h1 h5 h8
  have h10 : ¬ p true 0 5 := fun t => c499 h _x27 t h2 h1 h5 h8
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h12 : ¬ p true 0 1 := fun t => c15073 h h8 h2 h7 t h11 _x27 h1 h0 _x29 h5
  have h13 : ¬ p true 1 5 := fun t => c15087 h t h10 h9 h8 h6 h4 h2 h7 h12 h11 _x27 h5
  have h14 : ¬ p true 1 6 := fun t => c15114 h t h13 h10 h9 h7 h6 h4 h2 _x27 h1 h0 _x29
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h19 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h19 h11 _x3 _x27 h1 h0 _x29 h5)
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h22 : ¬ p false 1 4 := fun t => c14920 h _x17 _x27 h2 h11 _x4 h20 _x3 t h0 h21 h5
  have h23 : ¬ p false 4 6 := fun t => c508 h _x4 h17 h21 _x17 h20 t
  have h24 : ¬ p false 3 4 := fun t => c534 h _x4 h17 h16 h20 h18 t
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c1477 h h3 _x7 t _x15 h22 h24 _x19 h23)
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c1472 h h3 _x7 t _x15 h22 h24 _x19 h23)
  exact c306 h _x3 h17 h15 h20 h26 h25
theorem c15116 (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c524 h _x3 _x1 _x9 t _x21 _x17
  have h1 : ¬ p false 3 4 := fun t => c516 h _x5 _x1 _x9 t _x18 _x21
  exact c1473 h _x2 _x7 _x14 _x15 _x4 h1 _x19 h0
theorem c15117 (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c15116 h t _x14 _x4 _x17 _x1 _x5 _x15 _x18 _x2 _x21 _x19 _x3 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1474 h _x2 _x7 _x14 _x15 _x4 h0 _x19 t)
  exact c15022 h h1 _x14 _x15 _x18 _x2 _x1 _x4 _x21 _x5 h0 _x8 _x7
theorem c15118 (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c516 h _x5 _x1 _x9 t _x18 _x21
  exact c10301 h _x10 _x19 _x3 _x2 h0 _x15 _x9 _x21 _x18 _x7 _x12 _x5
theorem c15119 (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 2 := fun t => c15113 h t _x19 _x3 _x27 _x29 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 3 6 := fun t => c195 h _x27 h4 h5 h1 h0 t
  have h7 : ¬ p true 5 6 := fun t => c431 h _x27 h4 h5 h1 h2 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p true 0 3 := fun t => c243 h _x27 t h0 h1 h5 h8
  have h10 : ¬ p true 0 5 := fun t => c499 h _x27 t h2 h1 h5 h8
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h12 : ¬ p true 0 1 := fun t => c15073 h h8 h2 h7 t h11 _x27 h1 h0 _x29 h5
  have h13 : ¬ p true 1 5 := fun t => c15087 h t h10 h9 h8 h6 h4 h2 h7 h12 h11 _x27 h5
  have h14 : ¬ p true 1 6 := fun t => c15114 h t h13 h10 h9 h7 h6 h4 h2 _x27 h1 h0 _x29
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h20 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h20 h11 _x3 _x27 h1 h0 _x29 h5)
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h23 : ¬ p false 0 4 := fun t => c15115 h t _x17 _x15 _x19 _x3 _x27 _x29 _x7
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c15117 h t h23 _x17 h17 h18 _x15 h19 h3 h21 _x19 _x3 h22 _x7)
  have h25 : ¬ p false 2 3 := fun t => c306 h _x3 h17 h15 h21 h24 t
  have h26 : ¬ p false 1 4 := fun t => c15118 h t h25 h16 h17 h18 _x15 h19 h3 h21 _x19 _x3 _x7
  have h27 : p false 3 4 := Classical.byContradiction (fun t => c1481 h h3 _x7 h25 _x15 h23 h26 t _x19)
  have h28 : p false 4 6 := Classical.byContradiction (fun t => c1479 h h3 _x7 h25 _x15 h23 h26 _x19 t)
  exact c504 h h18 h17 h22 h27 h28 h21
theorem c15120 (_x4 : p false 0 4) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c588 h _x5 _x4 t _x8 _x18 _x21
  have h1 : ¬ p false 4 6 := fun t => c556 h _x4 _x3 _x8 _x10 _x21 t
  have h2 : ¬ p false 3 4 := fun t => c534 h _x4 _x1 _x10 _x21 _x18 t
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c1477 h _x2 _x7 t _x15 h0 h2 _x19 h1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c1472 h _x2 _x7 t _x15 h0 h2 _x19 h1)
  exact c306 h _x3 _x1 _x11 _x21 h4 h3
theorem c15121 (_x15 : ¬ p false 2 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p false 0 2 := fun t => c15113 h t _x19 _x3 _x27 _x29 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c195 h _x27 h4 h1 h0 h2 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 5 6 := fun t => c431 h _x27 h4 h1 h0 h7 t
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h10 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h10 h9 _x3 _x27 h0 h2 _x29 h1)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h14 : ¬ p true 0 3 := fun t => c243 h _x27 t h2 h0 h1 h13
  have h15 : ¬ p true 0 5 := fun t => c499 h _x27 t h7 h0 h1 h13
  have h16 : ¬ p true 0 1 := fun t => c15073 h h13 h7 h8 t h9 _x27 h0 h2 _x29 h1
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h19 : ¬ p true 1 5 := fun t => c15087 h t h15 h14 h13 h5 h4 h7 h8 h16 h9 _x27 h1
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : ¬ p true 1 6 := fun t => c15114 h t h19 h15 h14 h8 h5 h4 h7 _x27 h0 h2 _x29
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 3 5 := fun t => c15119 h t _x15 _x19 _x3 _x27 _x29 _x7
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c17 h h23 t)
  have h25 : ¬ p false 0 4 := fun t => c15120 h t h22 h20 h18 h17 _x15 h6 h3 h11 _x19 _x3 h12 _x7
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h25 t)
  have h27 : ¬ p true 2 3 := fun t => c725 h _x27 h26 h7 h24 t h13
  have h28 : ¬ p true 2 5 := fun t => c719 h _x27 h26 h2 h24 t h13
  exact c1705 h h14 _x29 h27 h5 h15 h19 h28 h8
theorem c15122 (_x26 : p true 0 5) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h5 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h5 h4 _x3 _x27 h3 h2 _x29 h0)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p false 1 4 := fun t => c14920 h _x17 _x27 h7 h4 _x4 h6 _x3 t h2 h1 h0
  have h9 : ¬ p false 0 2 := fun t => c15113 h t _x19 _x3 _x27 _x29 _x7
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c431 h _x27 h10 h0 h3 h7 t
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 2 6 := fun t => c15073 h t h7 h11 h12 h4 _x27 h3 h2 _x29 h0
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15121 h t _x19 _x3 _x27 _x29 _x7)
  have h15 : ¬ p true 1 6 := fun t => c501 h _x27 _x26 h7 h4 h0 t
  have h16 : ¬ p true 3 5 := fun t => c27 h _x26 h12 h0 h4 h2 t
  have h17 : ¬ p true 2 3 := fun t => c23 h _x26 h12 h0 t h2 h7
  have h18 : ¬ p true 1 5 := fun t => c15106 h _x26 t h12 h7 h4 _x27 h2 _x29 h0
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h21 : ¬ p true 2 5 := fun t => c14997 h t h15 h17 h16 h11 h13 _x26 _x27 h3 h2 _x29 h0
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h23 : ¬ p false 4 6 := fun t => c572 h _x4 _x3 _x17 h22 h19 t
  have h24 : ¬ p false 0 5 := fun t => c360 h t _x3 h20 h14 h19 h22
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h26 : ¬ p false 0 6 := fun t => c12250 h h24 _x4 _x17 h25 h14 h22 _x1 h23 _x7 h1 t
  exact c1024 h _x1 h9 h24 h26 h8 h5 _x19 h23
theorem c15123 (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c65 h _x23 _x22 _x31 t _x37 _x34
  have h1 : ¬ p true 0 3 := fun t => c81 h t _x23 _x28 _x31 _x40 _x37
  have h2 : ¬ p true 2 3 := fun t => c69 h _x23 _x22 _x31 _x40 _x37 t
  have h3 : ¬ p true 4 6 := fun t => c435 h _x27 _x23 _x28 _x31 _x40 t
  have h4 : ¬ p true 1 6 := fun t => c447 h _x27 _x23 _x34 _x40 _x31 t
  exact c1752 h h1 _x29 h2 h0 h4 _x36 h3 _x42
theorem c15124 (_x4 : p false 0 4) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 0 2 := fun t => c15113 h t _x19 _x3 _x27 _x29 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : ¬ p true 5 6 := fun t => c431 h _x27 h5 h0 h6 h3 t
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 2 6 := fun t => c15073 h t h3 h7 h8 h2 _x27 h6 h1 _x29 h0
  have h10 : ¬ p true 1 5 := fun t => c15123 h t h9 h8 h7 h5 h3 h2 _x27 h1 _x29 h0
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15121 h t _x19 _x3 _x27 _x29 _x7)
  have h13 : ¬ p true 3 6 := fun t => c195 h _x27 h5 h0 h6 h1 t
  have h14 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h14 h2 _x3 _x27 h6 h1 _x29 h0)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h17 : ¬ p true 0 5 := fun t => c15122 h t _x4 _x17 _x1 _x19 _x3 _x27 _x29 _x7
  have h18 : ¬ p false 4 6 := fun t => c556 h _x4 _x3 h16 h11 h15 t
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h21 : ¬ p true 2 3 := fun t => c143 h _x27 h8 h0 t h1 h20
  have h22 : ¬ p true 2 5 := fun t => c387 h _x27 h8 h0 t h3 h20
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c1705 h t _x29 h21 h13 h17 h10 h22 h7)
  have h25 : ¬ p false 1 6 := fun t => c360 h h19 _x3 h23 h12 t h11
  have h26 : ¬ p true 1 6 := fun t => c245 h _x27 h24 h1 h2 h0 t
  exact c11 h h25 h26
theorem c15125 (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 4 6 := fun t => c812 h _x9 _x8 _x17 _x14 _x15 t
  have h1 : ¬ p false 3 4 := fun t => c838 h _x11 _x9 t _x17 _x14 _x15
  exact c1022 h _x1 _x2 _x5 _x6 _x13 h1 _x19 h0
theorem c15126 (_x26 : p true 0 5) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p true 5 6 := fun t => c431 h _x27 h1 _x28 _x30 h0 t
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 2 6 := fun t => c15073 h t h0 h2 h3 _x34 _x27 _x30 _x37 _x29 _x28
  have h5 : ¬ p true 1 5 := fun t => c15123 h t h4 h3 h2 h1 h0 _x34 _x27 _x37 _x29 _x28
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 1 6 := fun t => c501 h _x27 _x26 h0 _x34 _x28 t
  have h9 : ¬ p true 3 5 := fun t => c27 h _x26 h3 _x28 _x34 _x37 t
  have h10 : ¬ p true 2 3 := fun t => c23 h _x26 h3 _x28 t _x37 h0
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p true 2 5 := fun t => c14997 h t h8 h10 h9 h2 h4 _x26 _x27 _x30 _x37 _x29 _x28
  have h14 : ¬ p false 0 5 := fun t => c360 h t _x3 h12 _x15 h11 h6
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : ¬ p false 0 6 := fun t => c358 h t _x3 h12 h15 h6 h11
  have h17 : ¬ p false 1 4 := fun t => c15125 h t h16 h15 h14 h11 _x17 _x1 _x15 _x2 _x19 _x13 h7
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c1024 h _x1 _x2 h14 h16 h17 _x13 _x19 t)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c1026 h _x1 _x2 h14 h16 h17 _x13 t _x19)
  exact c850 h h11 h6 h15 h12 h19 h18
theorem c15127 (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c431 h _x27 _x23 _x28 _x30 _x40 t
  have h1 : ¬ p true 3 6 := fun t => c195 h _x27 _x23 _x28 _x30 _x37 t
  have h2 : ¬ p true 0 3 := fun t => c245 h _x27 t _x37 _x34 _x28 _x32
  exact c15114 h _x32 _x31 _x26 h2 h0 h1 _x23 _x40 _x27 _x30 _x37 _x29
theorem c15128 (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 0 2 := fun t => c15113 h t _x19 _x3 _x27 _x29 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : ¬ p true 5 6 := fun t => c431 h _x27 h5 h0 h6 h3 t
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 2 6 := fun t => c15073 h t h3 h7 h8 h2 _x27 h6 h1 _x29 h0
  have h10 : ¬ p true 1 5 := fun t => c15123 h t h9 h8 h7 h5 h3 h2 _x27 h1 _x29 h0
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15121 h t _x19 _x3 _x27 _x29 _x7)
  have h13 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h13 h2 _x3 _x27 h6 h1 _x29 h0)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : ¬ p false 0 4 := fun t => c15124 h t _x17 _x1 _x19 _x3 _x27 _x29 _x7
  have h17 : ¬ p true 0 5 := fun t => c15126 h t _x17 _x1 h12 h4 _x19 h13 h2 _x3 _x27 h6 h1 _x29 h0
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : ¬ p true 1 6 := fun t => c15127 h t h17 h10 h5 h3 h2 _x27 h6 h1 _x29 h0
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 2 5 := fun t => c352 h h18 _x3 h15 h20 h12 t
  have h22 : ¬ p false 2 3 := fun t => c360 h h18 _x3 t h12 h20 h11
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h24 : ¬ p true 4 6 := fun t => c387 h _x27 h8 h0 h23 h3 t
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h24)
  have h26 : ¬ p false 3 4 := fun t => c568 h h18 _x3 t h25 h20 h11
  have h27 : ¬ p false 1 4 := fun t => c552 h h18 _x3 h15 t h25 h14
  exact c1486 h h4 _x7 h22 h21 h16 h27 h26 _x19
theorem c15129 (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 2 := fun t => c15113 h t _x19 _x3 _x27 _x29 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 5 6 := fun t => c431 h _x27 h4 h0 h1 h2 t
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : ¬ p true 3 6 := fun t => c195 h _x27 h4 h0 h1 h6 t
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 2 6 := fun t => c15073 h t h2 h5 h9 h8 _x27 h1 h6 _x29 h0
  have h11 : ¬ p true 1 5 := fun t => c15123 h t h10 h9 h5 h4 h2 h8 _x27 h6 _x29 h0
  have h12 : ¬ p false 3 5 := fun t => c15128 h t _x1 _x19 _x3 _x27 _x29 _x7
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c75 h t h4 h0 h1 h6 h13
  have h15 : ¬ p true 2 3 := fun t => c57 h h4 h9 h1 h2 h13 t
  have h16 : ¬ p true 0 3 := fun t => c77 h t h4 h0 h1 h2 h13
  have h17 : ¬ p true 2 5 := fun t => c53 h h4 h9 h1 h6 h13 t
  exact c1705 h h16 _x29 h15 h7 h14 h11 h17 h5
theorem c15131 (_x26 : p true 0 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15129 h t _x19 _x3 _x27 _x29 _x7)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15121 h t _x19 _x3 _x27 _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 2 := fun t => c15113 h t _x19 _x3 _x27 _x29 _x7
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c431 h _x27 h6 h2 h3 h4 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h10 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h10 h9 _x3 _x27 h3 h8 _x29 h2)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p true 2 6 := fun t => c499 h _x27 _x26 h4 h3 h2 t
  have h14 : ¬ p true 1 6 := fun t => c501 h _x27 _x26 h4 h9 h2 t
  have h15 : ¬ p true 3 5 := fun t => c75 h _x26 h6 h2 h3 h8 t
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 2 5 := fun t => c300 h _x3 h0 h16 h1 t _x17
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c14997 h h18 h14 t h15 h7 h13 _x26 _x27 h3 h8 _x29 h2)
  have h20 : ¬ p true 4 6 := fun t => c495 h _x27 _x26 h18 h2 h3 t
  have h21 : ¬ p true 1 5 := fun t => c87 h _x26 h6 h19 h8 h3 t
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h24 : ¬ p false 1 4 := fun t => c524 h _x3 h0 t h22 h11 _x17
  have h25 : ¬ p false 0 4 := fun t => c508 h t h0 h12 _x17 h11 h22
  have h26 : ¬ p false 3 4 := fun t => c536 h _x3 h0 h23 h11 h22 t
  have h27 : ¬ p false 2 3 := fun t => c294 h _x3 h0 h23 h11 h1 t
  exact c1486 h h5 _x7 h27 h17 h25 h24 h26 _x19
theorem c15132 (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p false 0 2 := fun t => c15113 h t _x19 _x3 _x27 _x29 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c195 h _x27 h5 h2 h1 h3 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15121 h t _x19 _x3 _x27 _x29 _x7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c15129 h t _x19 _x3 _x27 _x29 _x7)
  have h10 : ¬ p true 0 5 := fun t => c15131 h t _x17 _x19 _x3 _x27 _x29 _x7
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c282 h h11 h9 h0 h7 h8 t
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h14 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h14 h13 _x3 _x27 h1 h3 _x29 h2)
  have h16 : ¬ p false 2 3 := fun t => c276 h h11 h9 h0 t h8 h15
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h18 : ¬ p false 1 4 := fun t => c14920 h _x17 _x27 h17 h13 _x4 h15 _x3 t h3 h0 h2
  have h19 : ¬ p false 4 6 := fun t => c508 h _x4 h9 h0 _x17 h15 t
  exact c1482 h h4 _x7 h16 h12 h18 _x16 _x19 h19
theorem c15133 (_x10 : p false 1 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p false 0 2 := fun t => c15113 h t _x19 _x3 _x27 _x29 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15121 h t _x19 _x3 _x27 _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h7 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h7 h6 _x3 _x27 h0 h1 _x29 h5)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c15129 h t _x19 _x3 _x27 _x29 _x7)
  have h11 : ¬ p true 0 5 := fun t => c15131 h t _x17 _x19 _x3 _x27 _x29 _x7
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c276 h h12 h10 h9 t h4 h8
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c207 h _x27 h3 h14 h1 h0 t
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p true 3 6 := fun t => c195 h _x27 h3 h5 h0 h1 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 2 5 := fun t => c282 h h12 h10 h9 h18 h4 t
  have h20 : ¬ p false 3 4 := fun t => c13887 h _x3 h8 h10 _x10 h12 h16 h4 t h9 _x7
  have h21 : ¬ p false 0 4 := fun t => c15132 h t h20 _x17 _x19 _x3 _x27 _x29 _x7
  have h22 : ¬ p false 1 4 := fun t => c15103 h t h13 h19 h18 _x10 h21 h10 h12 _x17 h8 _x19 _x3 h9 _x7
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c1483 h h2 _x7 h13 h19 h21 h20 _x19 t)
  exact c11988 h h18 h13 h4 h22 h20 _x10 h23 h21 h10 h19 _x7 _x3 _x17
theorem c15134 (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15129 h t _x19 _x3 _x27 _x29 _x7)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15121 h t _x19 _x3 _x27 _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : ¬ p false 0 2 := fun t => c15113 h t _x19 _x3 _x27 _x29 _x7
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c195 h _x27 h6 h3 h2 h4 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h10 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h10 h9 _x3 _x27 h2 h4 _x29 h3)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p true 0 5 := fun t => c15131 h t _x17 _x19 _x3 _x27 _x29 _x7
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c276 h h15 h0 h13 t h1 h11
  have h17 : ¬ p false 2 5 := fun t => c282 h h15 h0 h13 h8 h1 t
  have h18 : ¬ p false 1 5 := fun t => c15133 h t _x17 _x19 _x3 _x27 _x29 _x7
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c435 h _x27 h6 h3 h19 h12 t
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h22 : ¬ p false 1 4 := fun t => c524 h _x3 h0 t h21 h11 _x17
  have h23 : ¬ p false 0 4 := fun t => c508 h t h0 h13 _x17 h11 h21
  have h24 : ¬ p false 3 4 := fun t => c504 h h15 h0 h13 t h21 h11
  exact c1486 h h5 _x7 h16 h17 h23 h22 h24 _x19
theorem c15135 (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c15101 h t _x19 h0 h1 _x3 _x27 h2 h3 _x29 h5)
  have h8 : ¬ p false 0 2 := fun t => c15113 h t _x19 _x3 _x27 _x29 _x7
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c195 h _x27 h9 h5 h2 h3 t
  have h11 : ¬ p true 5 6 := fun t => c431 h _x27 h9 h5 h2 h6 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15121 h t _x19 _x3 _x27 _x29 _x7)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c15129 h t _x19 _x3 _x27 _x29 _x7)
  have h15 : ¬ p false 3 5 := fun t => c15134 h t _x19 _x3 _x27 _x29 _x7
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c75 h t h9 h5 h2 h3 h16
  have h18 : ¬ p true 0 3 := fun t => c77 h t h9 h5 h2 h6 h16
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h20 : ¬ p false 2 3 := fun t => c276 h h19 h14 h4 t h13 h7
  have h21 : ¬ p false 2 5 := fun t => c282 h h19 h14 h4 h12 h13 t
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : ¬ p true 0 1 := fun t => c57 h h9 t h2 h6 h16 h22
  have h24 : ¬ p true 1 6 := fun t => c207 h _x27 h9 h22 h3 h2 t
  have h25 : ¬ p true 4 6 := fun t => c627 h _x27 h9 h22 h16 h6 t
  have h26 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h25)
  have h27 : ¬ p true 1 5 := fun t => c3292 h h17 h18 h23 h25 t h10 h22 h11 h2 h16 h24
  have h28 : ¬ p false 1 4 := fun t => c552 h h19 _x3 h4 t h26 h7
  have h29 : ¬ p false 3 4 := fun t => c504 h h19 h14 h4 t h26 h7
  have h30 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h27)
  have h31 : p false 0 4 := Classical.byContradiction (fun t => c1486 h h8 _x7 h20 h21 t h28 h29 _x19)
  exact c556 h h31 _x3 h4 h30 h7 h26
theorem c15136 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 5 6 := fun t => c383 h _x27 h4 h0 h3 _x40 t
  have h6 : ¬ p true 2 6 := fun t => c15073 h t _x40 h5 h4 h3 _x27 h2 h1 _x29 h0
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h9 : ¬ p true 3 6 := fun t => c147 h _x27 h4 h0 h3 h1 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h12 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p false 0 5 := fun t => c11645 h h10 h7 _x1 _x3 _x2 _x7 h11 _x17 h12 t
  have h15 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 h7 h8 t h13
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  exact c15106 h h16 h17 h4 _x40 h3 _x27 h1 _x29 h0
theorem c15137 (_x26 : p true 0 5) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 5 6 := fun t => c383 h _x27 h0 _x28 _x34 _x40 t
  have h2 : ¬ p true 2 6 := fun t => c15073 h t _x40 h1 h0 _x34 _x27 _x30 _x37 _x29 _x28
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 1 5 := fun t => c15123 h t h2 h0 h1 h3 _x40 _x34 _x27 _x37 _x29 _x28
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 1 6 := fun t => c501 h _x27 _x26 _x40 _x34 _x28 t
  have h9 : ¬ p true 3 5 := fun t => c27 h _x26 h0 _x28 _x34 _x37 t
  have h10 : ¬ p true 2 3 := fun t => c23 h _x26 h0 _x28 t _x37 _x40
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p true 2 5 := fun t => c14997 h t h8 h10 h9 h1 h2 _x26 _x27 _x30 _x37 _x29 _x28
  have h14 : ¬ p false 1 4 := fun t => c844 h h11 t _x19 _x17 h12 h6
  have h15 : ¬ p false 3 4 := fun t => c860 h h11 h5 _x19 t h12 h6
  have h16 : ¬ p false 4 6 := fun t => c798 h h5 h7 h12 h6 t _x19
  have h17 : ¬ p false 0 5 := fun t => c360 h t _x3 h12 h6 h11 h5
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c1025 h _x1 _x2 h17 t h14 _x13 h15 h16)
  exact c358 h h19 _x3 h12 h18 h5 h11
theorem c15138 (_x17 : p false 3 5) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 5 6 := fun t => c383 h _x27 h4 h0 h3 _x40 t
  have h6 : ¬ p true 2 6 := fun t => c15073 h t _x40 h5 h4 h3 _x27 h2 h1 _x29 h0
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h9 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p false 0 2 := fun t => c15136 h t _x17 _x40 _x1 _x3 _x27 _x29 _x7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c15123 h t h6 h4 h5 h12 _x40 h3 _x27 h1 _x29 h0
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p true 0 5 := fun t => c15137 h t h11 _x17 _x40 _x1 h8 h9 h3 _x3 _x27 h2 h1 _x29 h0
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p true 1 6 := fun t => c15127 h t h15 h13 h12 _x40 h3 _x27 h2 h1 _x29 h0
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c360 h h16 _x3 t h7 h18 h14
  have h20 : ¬ p false 4 6 := fun t => c558 h h16 _x3 h10 h18 t h8
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  exact c143 h _x27 h4 h0 h21 h1 h22
theorem c15139 (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 5 6 := fun t => c383 h _x27 h0 h6 h2 _x40 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c15073 h t _x40 h7 h0 h2 _x27 h3 h4 _x29 h6
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c15138 h t _x40 _x1 _x3 _x27 _x29 _x7
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c27 h t h0 h6 h2 h4 h12
  have h14 : ¬ p true 1 5 := fun t => c15112 h h0 h7 t h9 h12 _x40 h2 _x3 _x27 h3 h4 _x29 h6
  have h15 : ¬ p true 0 4 := fun t => c15027 h t h0 h12 h7 h13 _x40 _x3 _x27 h3 h4 _x29 h6
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : ¬ p false 0 2 := fun t => c344 h _x3 t h10 h8 h16 h5
  have h19 : ¬ p false 2 3 := fun t => c680 h h17 _x3 t h10 h8 h1
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  exact c57 h h20 h0 h3 _x40 h12 h21
theorem c15140 (_x26 : p true 0 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 2 3 := fun t => c171 h _x27 h2 h0 h1 t h3
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 3 := fun t => c243 h _x27 t h1 h0 h6 h3
  have h8 : ¬ p true 4 5 := fun t => c15139 h t _x1 _x3 _x27 _x29 _x7
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h10 : ¬ p true 3 6 := fun t => c147 h _x27 h2 h6 h9 h1 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h13 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p true 5 6 := fun t => c397 h _x26 h2 h0 h9 h3 t
  have h16 : ¬ p true 1 5 := fun t => c493 h _x27 _x26 t h0 h9 h3
  have h17 : ¬ p true 1 6 := fun t => c15078 h _x26 t h8 h4 h7 h3 h15 h10 h9 _x27 h0 _x29
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : ¬ p false 0 4 := fun t => c632 h t _x2 h5 h11 h18 h12
  have h22 : ¬ p false 0 6 := fun t => c322 h t _x2 h5 h14 h19 h18
  have h23 : ¬ p false 2 5 := fun t => c336 h _x3 _x2 t h18 h20 h14
  have h24 : ¬ p false 0 5 := fun t => c328 h t _x2 h5 h11 h20 h19
  exact c918 h _x1 h21 h24 h22 _x7 h13 h23 _x15
theorem c15141 (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 3 6 := fun t => c147 h _x27 h3 h1 h2 h0 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p true 2 3 := fun t => c171 h _x27 h3 h7 h0 t h8
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p true 0 5 := fun t => c15140 h t _x15 _x2 _x1 _x3 _x27 _x29 _x7
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c630 h h12 _x2 h10 h5 t h6
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : ¬ p false 1 4 := fun t => c82 h h12 _x2 h10 h15 t h6
  have h17 : ¬ p true 0 3 := fun t => c243 h _x27 t h0 h7 h1 h8
  have h18 : ¬ p true 4 5 := fun t => c15139 h t _x1 _x3 _x27 _x29 _x7
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h20 : ¬ p true 2 5 := fun t => c407 h _x27 h3 h19 t h2 h14
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c1703 h h17 _x29 h9 h4 h11 h20 h18 t)
  have h23 : ¬ p true 0 4 := fun t => c475 h _x27 t h2 h1 h19 h22
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h25 : ¬ p false 5 6 := fun t => c632 h h24 _x2 h10 h5 t h6
  have h26 : ¬ p false 0 6 := fun t => c722 h t h24 h6 h21 h10 h5
  exact c1374 h _x1 _x7 h16 _x10 h26 _x15 h13 h25
theorem c15142 (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c15139 h t _x1 _x3 _x27 _x29 _x7
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 6 := fun t => c147 h _x27 h4 h2 h3 h1 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : ¬ p true 0 3 := fun t => c243 h _x27 t h1 h8 h2 h10
  have h12 : ¬ p true 2 3 := fun t => c171 h _x27 h4 h8 h1 t h10
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p true 0 5 := fun t => c15140 h t _x15 _x2 _x1 _x3 _x27 _x29 _x7
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c630 h h15 _x2 h13 h6 t h7
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c15141 h t _x15 _x2 _x1 _x3 _x27 _x29 _x7)
  have h19 : ¬ p false 0 4 := fun t => c84 h t _x2 h13 h9 h18 h7
  have h20 : ¬ p false 1 6 := fun t => c328 h h15 _x2 h13 h6 t h18
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p true 5 6 := fun t => c14880 h h22 h4 _x27 h0 h21 h3 t h11 h1 _x29 h2
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c1703 h h11 _x29 h12 h5 h14 t h0 h23)
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c1704 h h11 _x29 h12 h5 h14 t h0 h23)
  exact c407 h _x27 h4 h25 h24 h3 h17
theorem c15143 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 3 6 := fun t => c147 h _x27 h3 h1 h2 h0 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h7 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15142 h t _x2 _x1 _x3 _x27 _x29 _x7)
  have h10 : ¬ p false 0 5 := fun t => c11645 h h5 h9 _x1 _x3 _x2 _x7 h6 _x17 h7 t
  have h11 : ¬ p false 4 6 := fun t => c664 h _x3 _x2 h9 t h6 _x17
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h14 : ¬ p true 5 6 := fun t => c385 h h12 h3 h1 h2 h13 t
  have h15 : ¬ p true 1 5 := fun t => c491 h _x27 h12 t h1 h2 h13
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  exact c344 h _x3 _x2 h9 h16 h17 h8
theorem c15144 (_x26 : p true 0 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 2 3 := fun t => c171 h _x27 h2 h0 h1 t h3
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 3 := fun t => c243 h _x27 t h1 h0 h6 h3
  have h8 : ¬ p true 4 5 := fun t => c15139 h t _x1 _x3 _x27 _x29 _x7
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h10 : ¬ p true 3 6 := fun t => c147 h _x27 h2 h6 h9 h1 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h13 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p true 5 6 := fun t => c397 h _x26 h2 h0 h9 h3 t
  have h16 : ¬ p true 1 5 := fun t => c493 h _x27 _x26 t h0 h9 h3
  have h17 : ¬ p true 1 6 := fun t => c15078 h _x26 t h8 h4 h7 h3 h15 h10 h9 _x27 h0 _x29
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c1702 h h7 _x29 h4 h10 h16 t h8 h15)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : ¬ p true 4 6 := fun t => c403 h _x26 h2 h0 t h3 h19
  have h22 : ¬ p false 0 4 := fun t => c580 h t _x3 h11 h20 h18 h12
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h24 : ¬ p false 0 5 := fun t => c558 h t _x3 h14 h20 h23 h12
  have h25 : ¬ p false 2 5 := fun t => c794 h h20 h14 h5 t h12 h23
  have h26 : ¬ p false 0 6 := fun t => c554 h t _x3 h14 h18 h12 h23
  exact c918 h _x1 h22 h24 h26 _x7 h13 h25 _x15
theorem c15145 (_x10 : ¬ p false 1 5) (_x26 : ¬ p true 0 5) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p true 5 6 := fun t => c443 h _x27 h3 _x34 _x30 h7 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c1703 h _x24 _x29 _x33 _x39 _x26 t _x40 h8)
  have h11 : ¬ p true 4 6 := fun t => c407 h _x27 h5 h7 h10 _x34 t
  have h12 : ¬ p true 0 4 := fun t => c471 h _x27 t _x30 h7 h10 h2
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : ¬ p false 1 6 := fun t => c558 h h0 _x3 h6 t h13 _x19
  exact c13995 h h14 h4 _x1 _x2 h9 h13 h1 h15 h0 _x10 _x15 h6
theorem c15146 (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c443 h _x27 _x23 _x34 _x30 t _x42
  exact c15067 h _x22 _x24 _x36 h0 _x40 _x39 _x42 _x34 _x27 _x30 _x37 _x29
theorem c15147 (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p true 4 5 := fun t => c15139 h t _x1 _x3 _x27 _x29 _x7
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 3 6 := fun t => c147 h _x27 h5 h3 h4 h2 t
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : ¬ p true 0 3 := fun t => c243 h _x27 t h2 h8 h3 h10
  have h12 : ¬ p true 2 3 := fun t => c171 h _x27 h5 h8 h2 t h10
  have h13 : ¬ p true 0 5 := fun t => c15144 h t _x15 _x1 _x3 _x27 _x29 _x7
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c15145 h t h13 h12 h11 _x15 _x2 h1 h6 _x1 h7 h4 _x3 _x27 h8 _x29)
  have h15 : ¬ p true 5 6 := fun t => c15146 h t h11 h10 h0 h1 h6 h5 h4 _x27 h8 h2 _x29
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c1703 h h11 _x29 h12 h6 h13 t h1 h15)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c1704 h h11 _x29 h12 h6 h13 t h1 h15)
  have h19 : ¬ p true 4 6 := fun t => c407 h _x27 h5 h18 h17 h4 t
  have h20 : ¬ p true 0 4 := fun t => c471 h _x27 t h8 h18 h17 h10
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  exact c556 h h22 _x3 h9 h14 h16 h21
theorem c15148 (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c395 h _x27 _x22 _x30 _x34 t _x42
  have h1 : ¬ p true 1 5 := fun t => c443 h _x27 _x23 _x34 _x30 t _x42
  have h2 : ¬ p true 2 6 := fun t => c397 h _x26 _x22 _x30 _x34 t _x42
  have h3 : ¬ p true 4 6 := fun t => c385 h _x26 _x22 _x28 _x34 t _x42
  have h4 : ¬ p true 1 6 := fun t => c445 h _x26 _x23 _x34 _x30 t _x42
  exact c1887 h h1 h0 _x38 _x40 h4 h2 _x39 h3
theorem c15149 (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 2 6 := fun t => c493 h _x27 _x26 _x31 h4 h3 t
  have h9 : ¬ p true 4 6 := fun t => c491 h _x27 _x26 _x31 h7 h3 t
  have h10 : ¬ p true 0 3 := fun t => c125 h _x26 t h5 h3 h7 _x31
  have h11 : ¬ p true 2 3 := fun t => c87 h _x26 h1 t h5 h4 _x31
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c1752 h h10 _x29 h11 _x38 t h8 h9 _x42)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h15 : ¬ p true 2 5 := fun t => c497 h _x27 _x26 t h3 h4 h13
  have h16 : ¬ p false 1 5 := fun t => c798 h t h6 h14 _x15 h12 h2
  have h17 : ¬ p false 0 5 := fun t => c678 h t _x3 h14 _x15 h12 h2
  have h18 : ¬ p false 1 4 := fun t => c800 h t h6 h14 _x15 h0 h2
  have h19 : ¬ p false 0 4 := fun t => c680 h t _x3 h14 _x15 h0 h2
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h21 : ¬ p false 1 6 := fun t => c794 h t h6 h14 h20 h2 h12
  have h22 : ¬ p false 0 6 := fun t => c674 h t _x3 h14 h20 h2 h12
  exact c868 h _x2 h19 h17 h22 _x7 h18 h16 h21
theorem c15150 (_x36 : p true 2 6) (_x31 : ¬ p true 1 5) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 0 3 := fun t => c243 h _x27 t _x37 _x30 _x28 _x36
  have h3 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 _x30 _x37 t _x36
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c1702 h h2 _x29 h3 _x39 _x31 t _x40 _x42)
  have h6 : ¬ p false 4 6 := fun t => c798 h h0 h1 h4 _x15 t _x19
  have h7 : ¬ p true 4 6 := fun t => c403 h _x26 _x22 _x30 t _x36 h5
  exact c20 h h6 h7
theorem c15151 (_x12 : p false 2 3) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 3 6 := fun t => c147 h _x27 h1 _x28 _x34 _x37 t
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 3 5 := fun t => c27 h _x26 h1 _x28 _x34 _x37 t
  have h5 : ¬ p true 5 6 := fun t => c15148 h t h4 _x26 h3 _x40 h2 h1 _x34 _x27 _x30 _x28
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 4 6 := fun t => c798 h h0 h7 _x12 _x15 t _x19
  have h9 : ¬ p false 1 4 := fun t => c800 h t h7 _x12 _x15 h6 _x19
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : ¬ p true 2 3 := fun t => c143 h _x27 h1 _x28 t _x37 h10
  have h12 : ¬ p true 2 5 := fun t => c495 h _x27 _x26 t _x28 _x30 h10
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c1702 h t _x29 h11 h2 _x31 h12 _x40 h5)
  have h15 : ¬ p false 0 6 := fun t => c350 h t _x3 h7 h0 h13 _x15
  have h16 : ¬ p true 1 6 := fun t => c245 h _x27 h14 _x37 _x34 _x28 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c352 h t _x3 h7 h17 _x15 h13
  have h19 : ¬ p false 3 4 := fun t => c860 h h17 h0 _x19 t _x12 _x15
  exact c1025 h _x1 _x2 h18 h15 h9 _x13 h19 h8
theorem c15152 (_x26 : p true 0 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15147 h t _x2 _x1 _x3 _x27 _x29 _x7)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p true 4 5 := fun t => c15139 h t _x1 _x3 _x27 _x29 _x7
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 3 6 := fun t => c147 h _x27 h6 h4 h5 h3 t
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h9 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h11 : ¬ p true 3 5 := fun t => c27 h _x26 h6 h4 h5 h3 t
  have h12 : ¬ p true 5 6 := fun t => c15148 h t h11 _x26 h1 h2 h7 h6 h5 _x27 h10 h4
  have h13 : ¬ p true 1 5 := fun t => c15149 h t h12 h11 _x26 h0 _x2 _x3 _x27 _x29 _x7
  have h14 : ¬ p true 2 6 := fun t => c15150 h t h13 h12 _x26 h0 h2 h7 h6 h8 _x27 h10 h3 _x29 h4
  have h15 : ¬ p false 2 3 := fun t => c15151 h t h13 _x26 h0 _x2 h2 _x1 h8 h9 h5 _x3 _x27 h10 h3 _x29 h4
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c207 h _x27 h1 h16 h3 h10 t
  have h18 : ¬ p true 2 5 := fun t => c51 h _x26 h6 h10 h3 h16 t
  have h19 : ¬ p true 4 6 := fun t => c143 h _x27 h6 h4 h16 h3 t
  exact c1887 h h13 h18 h11 h2 h17 h14 h7 h19
theorem c15153 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c14880 h _x32 _x22 _x27 _x40 _x25 _x34 _x42 t _x37 _x29 _x28)
  exact c245 h _x27 h0 _x37 _x34 _x28 _x32
theorem c15154 (_x42 : p true 5 6) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 2 5 := fun t => c395 h _x27 _x22 _x30 _x34 t _x42
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c700 h t _x3 h1 _x15 h4 _x19
  have h6 : ¬ p false 1 6 := fun t => c352 h _x5 _x3 h2 t _x15 h4
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  exact c15153 h h7 _x42 _x27 _x40 _x28 _x34 _x22 h8 _x37 _x29
theorem c15155 (_x36 : p true 2 6) (_x31 : p true 1 5) (_x26 : ¬ p true 0 5) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p true 5 6 := fun t => c15154 h t h0 _x15 _x40 _x22 _x19 _x34 _x3 _x27 _x30 _x37 _x29 _x28
  have h2 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h3 : ¬ p true 0 3 := fun t => c243 h _x27 t _x37 _x30 _x28 _x36
  have h4 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 _x30 _x37 t _x36
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c1703 h h3 _x29 h4 h2 _x26 t _x40 h1)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : ¬ p true 4 6 := fun t => c407 h _x27 _x22 _x31 h5 _x34 t
  have h8 : ¬ p false 4 6 := fun t => c678 h h0 _x3 h6 _x15 t _x19
  exact c20 h h8 h7
theorem c15156 (_x41 : p true 4 6) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 _x28 t _x37 _x41
  have h4 : ¬ p true 2 5 := fun t => c407 h _x27 _x22 _x31 t _x34 _x41
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c1703 h t _x29 h3 h1 _x26 h4 _x40 _x42)
  have h7 : ¬ p false 1 6 := fun t => c352 h h0 _x3 h2 t _x15 h5
  have h8 : ¬ p true 1 6 := fun t => c245 h _x27 h6 _x37 _x34 _x28 t
  exact c11 h h7 h8
theorem c15157 (_x20 : p false 4 6) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c558 h _x5 _x3 _x8 t _x20 _x19
  have h1 : ¬ p false 2 3 := fun t => c678 h _x5 _x3 t _x15 _x20 _x19
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  exact c207 h _x27 _x23 h3 _x37 _x30 h2
theorem c15158 (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c15139 h t _x1 _x3 _x27 _x29 _x7
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 6 := fun t => c147 h _x27 h4 h2 h3 h1 t
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15147 h t _x2 _x1 _x3 _x27 _x29 _x7)
  have h11 : ¬ p true 0 5 := fun t => c15152 h t _x2 _x1 _x3 _x27 _x29 _x7
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p true 5 6 := fun t => c15154 h t h12 h10 h0 h4 h6 h3 _x3 _x27 h7 h1 _x29 h2
  have h14 : ¬ p false 4 6 := fun t => c15157 h t h12 h10 h9 h6 _x3 _x27 h7 h1 h8
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c143 h _x27 h4 h2 t h1 h15
  have h17 : ¬ p true 1 5 := fun t => c15156 h h15 t h13 h11 h10 h0 h4 h3 _x3 _x27 h1 _x29 h2
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c1704 h t _x29 h16 h5 h11 h17 h0 h13)
  have h21 : ¬ p false 1 6 := fun t => c360 h h12 _x3 h18 h10 t h19
  have h22 : ¬ p true 1 6 := fun t => c245 h _x27 h20 h1 h3 h2 t
  exact c11 h h21 h22
theorem c15159 (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 3 6 := fun t => c147 h _x27 h6 h5 h1 h3 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 4 5 := fun t => c15139 h t _x1 _x3 _x27 _x29 _x7
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c15158 h t _x1 _x3 _x27 _x29 _x7)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15142 h t h10 _x1 _x3 _x27 _x29 _x7)
  have h12 : ¬ p false 3 5 := fun t => c15143 h h10 t _x1 _x3 _x27 _x29 _x7
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c27 h t h6 h5 h1 h3 h13
  have h15 : ¬ p true 5 6 := fun t => c515 h _x27 h6 h2 h3 h13 t
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h17 : ¬ p false 1 5 := fun t => c342 h h16 h10 h11 h8 h4 t
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c65 h t h6 h18 h13 h3 h1
  have h20 : ¬ p true 2 6 := fun t => c15155 h t h18 h14 h11 h9 h6 h0 h1 _x3 _x27 h2 h3 _x29 h5
  have h21 : ¬ p true 4 6 := fun t => c15156 h t h18 h15 h14 h11 h9 h6 h1 _x3 _x27 h3 _x29 h5
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h23 : ¬ p false 2 5 := fun t => c652 h _x3 h10 t h0 h22 h8
  have h24 : ¬ p false 2 3 := fun t => c630 h h16 h10 t h8 h22 h0
  have h25 : ¬ p false 1 6 := fun t => c558 h h16 _x3 h4 t h22 h0
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h25 t)
  have h29 : ¬ p true 0 3 := fun t => c365 h _x27 t h13 h26 h5 h28
  exact c15107 h h27 h19 h29 h28 h14 h20 h15 h7 h6 _x27 h3 h5
theorem c15160 (_x2 : p false 0 2) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c383 h _x27 _x22 _x28 _x34 _x40 t
  have h1 : ¬ p true 2 6 := fun t => c15073 h t _x40 h0 _x22 _x34 _x27 _x30 _x37 _x29 _x28
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 h4 t h3 h2
  have h6 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 h2 h3 t h4
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  exact c15112 h _x22 h0 h8 h1 h7 _x40 _x34 _x3 _x27 _x30 _x37 _x29 _x28
theorem c15161 (_x22 : p true 0 1) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h1 : ¬ p true 5 6 := fun t => c383 h _x27 _x22 _x28 _x34 _x40 t
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h4 : ¬ p true 2 6 := fun t => c15073 h t _x40 h1 _x22 _x34 _x27 _x30 _x37 _x29 _x28
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c15160 h t _x22 _x40 _x1 _x34 _x3 _x27 _x30 _x37 _x29 _x28
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c15123 h t h4 _x22 h1 h7 _x40 _x34 _x27 _x37 _x29 _x28
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c532 h _x3 _x1 h9 _x19 t h2
  have h11 : ¬ p false 2 3 := fun t => c294 h _x3 _x1 h9 h3 h5 t
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  exact c143 h _x27 _x22 _x28 h13 _x37 h12
theorem c15163 (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c12539 h t _x15 _x11 _x17 h0 _x9 _x21 _x12 _x4 _x2 _x10 _x1 _x28 _x8)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c1835 h _x4 _x9 _x13 _x16 t _x11 _x15 _x21)
  exact c330 h h2 _x2 _x14 _x10 _x8 h1
theorem c15164 (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c15163 h t _x11 _x17 _x15 _x16 _x9 _x12 _x14 _x10 _x4 _x2 _x1 _x13 _x8 _x28)
  have h1 : ¬ p false 3 6 := fun t => c296 h _x2 _x1 _x10 h0 t _x12
  have h2 : ¬ p false 0 6 := fun t => c322 h t _x2 _x12 _x8 _x10 h0
  exact c1836 h _x4 _x9 _x13 _x16 h2 _x11 _x15 h1
theorem c15165 (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 3 5 := fun t => c787 h _x30 _x28 h1 _x42 t _x37
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c15164 h t h3 _x28 _x15 _x16 _x9 _x12 _x14 _x10 h0 _x2 _x1 _x13 _x8)
  have h5 : ¬ p false 5 6 := fun t => c308 h _x2 _x1 h4 t h3 _x12
  have h6 : ¬ p false 3 6 := fun t => c332 h _x3 _x2 _x14 _x10 h4 t
  have h7 : ¬ p false 0 6 := fun t => c326 h t _x2 _x12 h3 _x10 h4
  exact c1833 h h0 _x9 _x13 _x16 h7 _x15 h6 h5
theorem c15166 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 _x30 _x40 _x42
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 h1
  have h3 : ¬ p true 1 5 := fun t => c15111 h _x42 t h1 _x40 _x34 _x3 _x27 _x28
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h6 : ¬ p true 2 5 := fun t => c467 h _x27 h4 _x30 _x28 t _x42
  have h7 : ¬ p true 2 3 := fun t => c15098 h t h5 h4 _x42 _x40 _x3 _x27 _x30 _x37 _x28
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : ¬ p false 1 4 := fun t => c104 h _x3 h1 h8 _x19 t _x8
  have h11 : ¬ p false 3 4 := fun t => c40 h h1 _x1 _x8 t _x19 h8
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15165 h t h11 h10 h9 h8 h5 h1 _x42 _x1 _x13 _x3 _x30 _x37 _x8 _x28)
  have h13 : ¬ p false 5 6 := fun t => c344 h _x3 h1 h12 t h5 _x8
  have h14 : ¬ p false 4 6 := fun t => c412 h h1 _x1 h5 _x19 t h12
  have h15 : ¬ p false 3 6 := fun t => c288 h _x3 _x1 h5 h8 h12 t
  have h16 : ¬ p false 0 6 := fun t => c350 h t _x3 _x8 h5 h8 h12
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1834 h h2 h10 _x13 h11 h16 t h15 h13)
  have h20 : ¬ p true 3 5 := fun t => c2332 h _x37 t _x42 h17 _x40 h18
  have h21 : ¬ p false 3 5 := fun t => c340 h _x3 h1 h12 h19 h5 t
  exact c17 h h21 h20
theorem c15167 (_x12 : p false 2 3) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c56 h _x2 _x1 t _x19 _x17 _x12
  have h1 : ¬ p false 3 4 := fun t => c68 h _x2 _x1 _x10 _x19 t _x12
  have h2 : ¬ p false 3 6 := fun t => c296 h _x2 _x1 _x10 _x21 t _x12
  have h3 : ¬ p false 0 6 := fun t => c322 h t _x2 _x12 _x8 _x10 _x21
  have h4 : ¬ p false 1 6 := fun t => c324 h _x5 _x2 _x12 _x8 t _x21
  exact c1836 h _x4 h0 _x13 h1 h3 h4 _x15 h2
theorem c15168 (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15159 h t _x3 _x27 _x29 _x7)
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 h0 _x2
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h8 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h10 : ¬ p true 5 6 := fun t => c15166 h t _x40 h0 h9 h8 h7 _x3 _x27 h6 h5 h4 h3
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h13 : ¬ p true 0 5 := fun t => c499 h _x27 t _x40 h6 h3 h12
  have h14 : ¬ p true 3 5 := fun t => c15110 h h12 t _x2 h11 _x40 h7 _x3 _x27 h6 h5 _x29 h3
  have h15 : ¬ p true 1 5 := fun t => c483 h _x27 h2 _x40 t h3 h12
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h19 : ¬ p false 2 3 := fun t => c15167 h t h18 h17 h16 _x15 h1 _x2 h11 h0 h9 h8 h4
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 3 6 := fun t => c251 h _x27 h2 h6 h3 h20 t
  have h22 : ¬ p true 1 6 := fun t => c261 h _x27 h2 h5 h20 h3 t
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h25 : ¬ p false 2 5 := fun t => c284 h _x2 h0 h4 h23 h11 t
  have h26 : ¬ p false 4 6 := fun t => c532 h _x3 h0 h18 h9 t h23
  have h27 : ¬ p false 1 4 := fun t => c520 h _x3 h0 t h9 h11 h23
  have h28 : ¬ p false 3 4 := fun t => c548 h _x3 h0 h24 h11 h9 t
  exact c1465 h _x7 h19 h25 _x15 h1 h27 h28 h26
theorem c15169 (_x2 : p false 0 2) (_x40 : p true 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h5 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c15159 h t _x3 _x27 _x29 _x7)
  have h8 : ¬ p true 5 6 := fun t => c15166 h t _x40 h7 h6 h5 h4 _x3 _x27 h3 h2 h1 h0
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 0 1 := fun t => c15161 h t _x40 h7 h6 h4 _x3 _x27 h3 h2 _x29 h0
  have h11 : ¬ p false 0 4 := fun t => c4881 h t _x3 h7 _x2
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15168 h t _x2 _x40 _x3 _x27 _x29 _x7)
  have h14 : ¬ p false 1 4 := fun t => c400 h _x2 h7 t h6 h9 h13
  have h15 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 h13 h9 t h1
  have h16 : ¬ p false 3 5 := fun t => c280 h _x2 h7 h1 t h9 h13
  have h17 : ¬ p false 3 4 := fun t => c668 h _x3 _x2 h13 h9 h6 t
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h20 : ¬ p true 2 6 := fun t => c483 h _x27 h12 _x40 h18 h0 t
  have h21 : ¬ p true 0 2 := fun t => c79 h h12 t h0 h18 h19 h2
  have h22 : ¬ p true 1 6 := fun t => c599 h _x27 h12 h2 h19 h18 t
  have h23 : ¬ p true 3 6 := fun t => c591 h _x27 h12 h3 h18 h19 t
  have h24 : ¬ p true 0 3 := fun t => c127 h h12 t h19 h18 h0 h4
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c1155 h h10 h21 h24 t h22 h20 h23 h8)
  have h27 : ¬ p false 2 5 := fun t => c336 h _x3 _x2 t h9 h25 h1
  have h28 : ¬ p true 2 3 := fun t => c131 h h26 h12 h3 h0 t h19
  have h29 : p false 0 5 := Classical.byContradiction (fun t => c1786 h h11 h14 h5 h17 t h15 h27 h16)
  have h30 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h28)
  exact c276 h h29 h7 h1 h30 h13 h9
theorem c15170 (_x15 : ¬ p false 2 6) (_x40 : p true 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15159 h t _x3 _x27 _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h7 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h8 : ¬ p true 5 6 := fun t => c15166 h t _x40 h1 h0 h7 h6 _x3 _x27 h5 h4 h3 h2
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c15169 h t _x40 _x3 _x27 _x29 _x7
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c195 h _x27 h11 h2 h5 h4 t
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c512 h t h1 h3 h13 h9 h0
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p false 1 4 := fun t => c520 h _x3 h1 t h0 h9 h13
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h18 : ¬ p true 0 3 := fun t => c243 h _x27 t h4 h5 h2 h17
  have h19 : ¬ p true 0 5 := fun t => c499 h _x27 t _x40 h5 h2 h17
  have h20 : ¬ p true 1 5 := fun t => c483 h _x27 h15 _x40 t h2 h17
  have h21 : ¬ p true 1 6 := fun t => c15114 h t h20 h19 h18 h8 h12 h11 _x40 _x27 h5 h4 _x29
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : ¬ p false 4 6 := fun t => c558 h h22 _x3 h3 h23 t h0
  have h25 : ¬ p false 3 4 := fun t => c548 h _x3 h1 h23 h9 h0 t
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c1475 h h10 _x7 t _x15 h14 h16 h25 h24)
  have h27 : p false 2 3 := Classical.byContradiction (fun t => c1480 h h10 _x7 t _x15 h14 h16 h25 h24)
  exact c306 h _x3 h1 h23 h9 h26 h27
theorem c15171 (_x31 : p true 1 5) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c79 h _x25 _x23 _x28 _x31 t _x37
  have h1 : ¬ p true 4 6 := fun t => c435 h _x27 _x23 _x28 _x31 _x40 t
  have h2 : ¬ p true 1 6 := fun t => c447 h _x27 _x23 _x34 _x40 _x31 t
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  exact c544 h _x3 _x1 h5 h4 _x19 h3
theorem c15172 (_x40 : p true 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15159 h t _x3 _x27 _x29 _x7)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h2 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 5 6 := fun t => c15166 h t _x40 h0 h1 h2 h3 _x3 _x27 h4 h5 h6 h7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c15169 h t _x40 _x3 _x27 _x29 _x7
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c195 h _x27 h11 h7 h4 h5 t
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c520 h _x3 h0 t h1 h9 h13
  have h15 : ¬ p false 0 4 := fun t => c512 h t h0 h6 h13 h9 h1
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15170 h t _x40 _x3 _x27 _x29 _x7)
  have h18 : ¬ p true 1 5 := fun t => c15171 h t h16 h11 _x40 h0 h1 h3 _x3 _x27 h5 h7
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c532 h _x3 h0 h19 h1 t h13
  have h21 : ¬ p false 2 3 := fun t => c294 h _x3 h0 h19 h9 h17 t
  have h22 : ¬ p false 2 5 := fun t => c288 h _x3 h0 h19 t h17 h13
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c1485 h h10 _x7 h21 h22 h15 h14 t h20)
  have h25 : ¬ p true 1 6 := fun t => c261 h _x27 h16 h5 h23 h7 t
  have h26 : ¬ p false 1 6 := fun t => c548 h _x3 h0 t h9 h1 h24
  exact c11 h h26 h25
theorem c15173 (_x31 : p true 1 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 2 5 := fun t => c471 h _x27 h2 _x30 _x31 t h0
  have h4 : ¬ p true 5 6 := fun t => c475 h _x27 h2 _x34 _x28 _x31 t
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h7 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 h5 _x19 t _x8
  have h8 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 _x8 t _x19 h5
  have h9 : ¬ p false 3 6 := fun t => c284 h _x2 _x1 _x8 t h6 h5
  have h10 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 h5 h6 t _x8
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c1836 h h1 h7 _x13 h8 t h10 _x15 h9)
  have h13 : ¬ p true 2 3 := fun t => c251 h _x27 h2 _x30 _x28 t h11
  have h14 : ¬ p false 2 3 := fun t => c274 h h12 _x1 _x8 t h5 h6
  exact c12 h h14 h13
theorem c15174 (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p true 2 5 := fun t => c467 h _x27 h1 _x30 _x28 t _x42
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 h3 _x19 t _x8
  have h5 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 _x8 t _x19 h3
  have h6 : ¬ p false 2 3 := fun t => c15165 h _x15 h5 h4 t h3 _x10 _x2 _x42 _x1 _x13 _x3 _x30 _x37 _x8 _x28
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c251 h _x27 h1 _x30 _x28 h7 t
  have h9 : ¬ p true 1 6 := fun t => c261 h _x27 h1 _x37 h7 _x28 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  exact c332 h _x3 _x2 h3 _x10 h11 h10
theorem c15175 (_x9 : p false 1 4) (_x12 : p false 2 3) (_x36 : p true 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c56 h _x2 _x1 _x9 _x19 t _x12
  have h1 : ¬ p false 0 5 := fun t => c82 h t _x2 _x12 _x8 _x9 _x19
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  exact c737 h _x27 h3 h2 _x37 _x34 _x36
theorem c15176 (_x12 : p false 2 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x8 : p false 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h2 : ¬ p false 3 4 := fun t => c68 h _x2 _x1 _x10 _x19 t _x12
  have h3 : ¬ p false 3 6 := fun t => c296 h _x2 _x1 _x10 _x21 t _x12
  have h4 : ¬ p false 0 6 := fun t => c322 h t _x2 _x12 _x8 _x10 _x21
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h6 : ¬ p false 1 4 := fun t => c15175 h t _x12 h0 _x2 _x1 _x19 _x34 _x27 _x37 _x8
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c1836 h h1 h6 _x13 h2 h4 t _x15 h3)
  have h8 : ¬ p false 2 5 := fun t => c336 h _x3 _x2 t _x21 h7 _x8
  have h9 : ¬ p false 0 5 := fun t => c324 h t _x2 _x12 _x8 h7 _x21
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  exact c733 h _x27 h11 h10 _x34 _x37 h5
theorem c15177 (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15159 h t _x3 _x27 _x29 _x7)
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 h0 _x2
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h4 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 1 5 := fun t => c15173 h t _x15 _x2 h0 h3 h4 h5 _x3 _x27 h6 h8 h9
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p true 5 6 := fun t => c15174 h t h11 _x15 _x2 h0 h3 h4 _x3 _x27 h6 h7 h8 h9
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c15176 h t h13 h11 _x15 _x2 h0 h3 h4 h5 _x3 _x27 h7 h8
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c251 h _x27 h2 h6 h9 h15 t
  have h17 : ¬ p true 1 6 := fun t => c261 h _x27 h2 h7 h15 h9 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 2 5 := fun t => c284 h _x2 h0 h8 h18 h13 t
  have h21 : ¬ p false 1 4 := fun t => c520 h _x3 h0 t h3 h13 h18
  have h22 : ¬ p false 4 6 := fun t => c532 h _x3 h0 h11 h3 t h18
  have h23 : ¬ p false 3 4 := fun t => c548 h _x3 h0 h19 h13 h3 t
  exact c1465 h _x7 h14 h20 _x15 h1 h21 h23 h22
theorem c15178 (_x31 : p true 1 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p true 5 6 := fun t => c475 h _x27 h1 _x34 _x28 _x31 t
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c400 h _x2 _x1 t _x19 h3 _x15
  have h5 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 _x15 h3 t _x8
  have h6 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 _x8 t h3 _x15
  have h7 : ¬ p false 3 4 := fun t => c668 h _x3 _x2 _x15 h3 _x19 t
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h9 : ¬ p true 0 2 := fun t => c79 h h1 t _x28 _x31 h8 _x37
  have h10 : ¬ p true 1 6 := fun t => c599 h _x27 h1 _x37 h8 _x31 t
  have h11 : ¬ p true 3 6 := fun t => c591 h _x27 h1 _x30 _x31 h8 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : ¬ p false 2 5 := fun t => c336 h _x3 _x2 t h3 h12 _x8
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c1786 h h0 h4 _x13 h7 t h5 h13 h6)
  have h16 : ¬ p true 0 1 := fun t => c31 h h1 t _x28 h14 h8 _x37
  have h17 : ¬ p true 2 6 := fun t => c719 h _x27 h1 _x37 h8 h14 t
  have h18 : ¬ p false 2 3 := fun t => c276 h h15 _x1 _x8 t _x15 h3
  have h19 : ¬ p true 2 3 := fun t => c3611 h h9 h16 _x30 h11 _x37 _x34 h10 _x31 t h2 h17 h14 _x28
  exact c12 h h18 h19
theorem c15179 (_x2 : p false 0 2) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15159 h t _x3 _x27 _x29 _x7)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h2 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 0 4 := fun t => c4881 h t _x3 h0 _x2
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15177 h t _x2 _x3 _x27 _x29 _x7)
  have h11 : ¬ p true 1 5 := fun t => c15178 h t h10 _x2 h0 h1 h2 h3 _x3 _x27 h4 h5 h6 h7
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c344 h _x3 _x2 h10 t h12 h6
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c467 h _x27 h9 h4 h7 t h14
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 h16 h1 t h6
  have h18 : ¬ p false 3 4 := fun t => c40 h _x2 h0 h6 t h1 h16
  have h19 : ¬ p false 3 6 := fun t => c288 h _x3 h0 h12 h16 h10 t
  have h20 : ¬ p false 0 6 := fun t => c350 h t _x3 h6 h12 h16 h10
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1834 h h8 h17 h2 h18 h20 t h19 h13)
  have h23 : ¬ p true 0 2 := fun t => c195 h _x27 t h7 h4 h5 h21
  have h24 : ¬ p true 0 1 := fun t => c147 h _x27 t h7 h3 h5 h21
  have h25 : ¬ p true 2 3 := fun t => c251 h _x27 h9 h4 h7 t h21
  have h26 : ¬ p false 3 5 := fun t => c340 h _x3 _x2 h10 h22 h12 t
  have h27 : p true 3 5 := Classical.byContradiction (fun t => c17 h h26 t)
  have h28 : ¬ p true 2 6 := fun t => c787 h h4 h7 t h14 h27 h5
  have h29 : ¬ p true 1 6 := fun t => c755 h t h7 h3 h5 h27 h14
  exact c1199 h h24 _x29 h11 h29 h23 h25 h15 h28
theorem c15180 (_x31 : p true 1 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 0 3 := fun t => c243 h _x27 t h2 h1 h0 h3
  have h5 : ¬ p false 0 2 := fun t => c15179 h t _x3 _x27 _x29 _x7
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c195 h _x27 h6 h0 h1 h2 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 4 5 := fun t => c15172 h t _x3 _x27 _x29 _x7
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c15159 h t _x3 _x27 _x29 _x7)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p true 5 6 := fun t => c443 h _x27 h6 h12 h1 _x31 t
  have h15 : ¬ p true 0 5 := fun t => c493 h _x27 t _x31 h1 h12 h3
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h18 : ¬ p false 1 4 := fun t => c520 h _x3 h10 t h11 h16 h8
  have h19 : ¬ p false 0 4 := fun t => c512 h t h10 h13 h8 h16 h11
  have h20 : ¬ p false 4 6 := fun t => c510 h h17 h10 h13 h8 t h11
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h22 : ¬ p true 2 5 := fun t => c471 h _x27 h21 h1 _x31 t h3
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c1703 h h4 _x29 t h7 h15 h22 h9 h14)
  have h25 : ¬ p true 1 6 := fun t => c261 h _x27 h21 h2 h24 h0 t
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h27 : ¬ p false 3 4 := fun t => c548 h _x3 h10 h26 h16 h11 t
  have h28 : ¬ p false 2 3 := fun t => c306 h _x3 h10 h26 h16 h23 t
  exact c1480 h h5 _x7 h28 _x15 h19 h18 h27 h20
theorem c15181 (_x11 : ¬ p false 1 6) (_x42 : p true 5 6) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15179 h t _x3 _x27 _x29 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15159 h t _x3 _x27 _x29 _x7)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : ¬ p true 3 6 := fun t => c195 h _x27 h1 h3 h2 h5 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h9 : ¬ p true 1 5 := fun t => c15180 h t _x15 _x3 _x27 _x29 _x7
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c532 h _x3 h4 h10 h8 t h7
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c433 h t h1 h3 h2 h12 _x42
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h15 : ¬ p true 0 3 := fun t => c243 h _x27 t h5 h2 h3 h14
  have h16 : ¬ p true 4 5 := fun t => c15172 h t _x3 _x27 _x29 _x7
  have h17 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h20 : ¬ p true 2 3 := fun t => c207 h _x27 h1 t h5 h2 h19
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c1706 h h15 _x29 h20 h6 h13 h9 t h16)
  have h23 : ¬ p true 0 4 := fun t => c467 h _x27 t h2 h3 h22 _x42
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h25 : ¬ p false 5 6 := fun t => c512 h h24 h4 h18 h7 t h8
  have h26 : ¬ p false 2 5 := fun t => c36 h h24 h4 h18 h21 t h8
  have h27 : ¬ p false 0 6 := fun t => c602 h t h24 h8 h10 h18 h7
  exact c1574 h h0 _x7 h17 h26 h27 _x11 h11 h25
theorem c15182 (_x42 : p true 5 6) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15159 h t _x3 _x27 _x29 _x7)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p false 0 2 := fun t => c15179 h t _x3 _x27 _x29 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c195 h _x27 h5 h2 h1 h3 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h9 : ¬ p true 1 5 := fun t => c15180 h t _x15 _x3 _x27 _x29 _x7
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c532 h _x3 h0 h10 h8 t h7
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h14 : ¬ p true 3 5 := fun t => c635 h _x27 h5 h13 h3 t _x42
  have h15 : ¬ p true 0 5 := fun t => c433 h t h5 h2 h1 h12 _x42
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c15181 h t _x42 _x15 _x3 _x27 _x29 _x7)
  have h19 : ¬ p false 0 4 := fun t => c540 h t h0 h18 h7 h16 h8
  have h20 : ¬ p false 3 4 := fun t => c538 h h17 h0 h18 h7 t h8
  have h21 : ¬ p false 1 4 := fun t => c578 h h17 _x3 h7 h18 t h8
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c1475 h h4 _x7 t _x15 h19 h21 h20 h11)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c1480 h h4 _x7 t _x15 h19 h21 h20 h11)
  exact c302 h h17 h0 h18 h7 h23 h22
theorem c15183 (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c207 h _x27 _x23 t _x37 _x30 _x32
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1704 h _x24 _x29 h0 _x39 t _x31 _x40 _x42)
  exact c15078 h h1 _x32 _x40 h0 _x24 _x36 _x42 _x39 _x34 _x27 _x30 _x29
theorem c15184 (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p false 0 2 := fun t => c15179 h t _x3 _x27 _x29 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c195 h _x27 h4 h1 h0 h2 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 4 5 := fun t => c15172 h t _x3 _x27 _x29 _x7
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15159 h t _x3 _x27 _x29 _x7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h13 : ¬ p true 0 3 := fun t => c243 h _x27 t h2 h0 h1 h12
  have h14 : ¬ p true 1 5 := fun t => c15180 h t _x15 _x3 _x27 _x29 _x7
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c532 h _x3 h8 h15 h9 t h6
  have h17 : ¬ p true 5 6 := fun t => c15182 h t _x15 _x3 _x27 _x29 _x7
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c520 h _x3 h8 t h9 h18 h6
  have h20 : ¬ p false 0 4 := fun t => c512 h t h8 h11 h6 h18 h9
  have h21 : ¬ p true 1 6 := fun t => c15183 h t h17 h14 h13 h12 h5 h4 h7 h10 _x27 h0 h2 _x29
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 3 4 := fun t => c548 h _x3 h8 h22 h18 h9 t
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c1475 h h3 _x7 t _x15 h20 h19 h23 h16)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c1480 h h3 _x7 t _x15 h20 h19 h23 h16)
  exact c306 h _x3 h8 h22 h18 h24 h25
theorem c15185 (_x42 : p true 5 6) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15184 h t _x3 _x27 _x29 _x7)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p false 0 2 := fun t => c15179 h t _x3 _x27 _x29 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c195 h _x27 h5 h2 h1 h3 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15159 h t _x3 _x27 _x29 _x7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h10 : ¬ p false 2 4 := fun t => c15094 h t _x3 _x27 _x29 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c15062 h t _x3 _x27 _x29 _x7)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p true 1 5 := fun t => c443 h _x27 h5 h11 h1 t _x42
  have h14 : ¬ p true 3 5 := fun t => c635 h _x27 h5 h11 h3 t _x42
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : ¬ p false 4 6 := fun t => c532 h _x3 h8 h15 h9 t h7
  have h18 : ¬ p false 2 5 := fun t => c288 h _x3 h8 h15 t h0 h7
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h20 : ¬ p true 0 4 := fun t => c467 h _x27 t h1 h2 h19 _x42
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c512 h h21 h8 h12 h7 t h9
  have h23 : ¬ p false 1 6 := fun t => c540 h h21 h8 t h7 h16 h9
  have h24 : ¬ p false 0 6 := fun t => c602 h t h21 h9 h15 h12 h7
  exact c1574 h h4 _x7 h10 h18 h24 h23 h17 h22
theorem c15186 (_x31 : p true 1 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15159 h t _x3 _x27 _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : ¬ p false 0 2 := fun t => c15179 h t _x3 _x27 _x29 _x7
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c195 h _x27 h6 h3 h2 h4 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p true 5 6 := fun t => c15185 h t _x3 _x27 _x29 _x7
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c512 h t h1 h9 h8 h11 h0
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15184 h t _x3 _x27 _x29 _x7)
  have h15 : ¬ p true 3 5 := fun t => c79 h h13 h6 h3 _x31 t h4
  have h16 : ¬ p true 0 5 := fun t => c15149 h _x31 h10 h15 t h14 h5 _x3 _x27 _x29 _x7
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 2 5 := fun t => c282 h h17 h1 h9 h8 h14 t
  have h19 : ¬ p false 4 6 := fun t => c510 h h17 h1 h9 h8 t h0
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  exact c451 h _x27 h6 h20 _x31 h2 h21
theorem c15187 (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c15135 h t _x3 _x27 _x29 _x7)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15159 h t _x3 _x27 _x29 _x7)
  have h6 : ¬ p false 0 2 := fun t => c15179 h t _x3 _x27 _x29 _x7
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c195 h _x27 h7 h3 h0 h1 t
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15184 h t _x3 _x27 _x29 _x7)
  have h11 : ¬ p true 5 6 := fun t => c15185 h t _x3 _x27 _x29 _x7
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c520 h _x3 h5 t h4 h12 h9
  have h14 : ¬ p false 0 4 := fun t => c512 h t h5 h2 h9 h12 h4
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c15186 h t _x3 _x27 _x29 _x7
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c532 h _x3 h5 h17 h4 t h9
  have h19 : ¬ p false 2 5 := fun t => c288 h _x3 h5 h17 t h10 h9
  have h20 : ¬ p false 2 3 := fun t => c294 h _x3 h5 h17 h12 h10 t
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c1485 h h6 _x7 h20 h19 h14 h13 t h18)
  have h23 : ¬ p true 1 6 := fun t => c261 h _x27 h15 h1 h21 h3 t
  have h24 : ¬ p false 1 6 := fun t => c548 h _x3 h5 t h12 h4 h22
  exact c11 h h24 h23
theorem c15188 (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 2 5 := fun t => c33 h h1 h0 _x28 t h2 _x37
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c243 h _x27 h1 _x37 _x30 _x28 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c383 h _x27 h0 _x28 t h2 _x42
  have h8 : ¬ p true 1 5 := fun t => c563 h _x27 h1 _x37 _x30 t _x42
  have h9 : ¬ p true 3 5 := fun t => c515 h _x27 h0 _x30 _x37 t _x42
  have h10 : ¬ p true 3 6 := fun t => c521 h h1 h0 _x30 h2 _x42 t
  have h11 : ¬ p true 1 6 := fun t => c549 h h1 h0 t _x42 h2 _x37
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h17 : ¬ p false 1 4 := fun t => c832 h h13 t h12 h6 h15 h14
  have h18 : ¬ p false 4 6 := fun t => c822 h h13 _x8 h15 t h12 h4
  have h19 : ¬ p false 0 5 := fun t => c342 h t _x2 h6 h15 _x8 h13
  have h20 : ¬ p false 0 6 := fun t => c330 h t _x2 h4 h13 _x8 h15
  have h21 : ¬ p false 3 4 := fun t => c856 h h16 h13 h14 t h12 h6
  exact c1018 h _x1 _x3 h19 h20 h17 h21 _x19 h18
theorem c15189 (_x12 : p false 2 3) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c708 h t _x4 _x13 _x12 _x18 _x21
  have h1 : ¬ p false 0 6 := fun t => c256 h t _x4 _x13 _x12 _x8 _x11
  have h2 : ¬ p false 4 6 := fun t => c204 h _x4 _x2 _x12 _x8 _x11 t
  exact c1018 h _x1 _x3 h0 h1 _x9 _x16 _x19 h2
theorem c15190 (_x4 : p false 0 4) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c824 h t _x8 _x18 _x21 _x14 _x13
  have h1 : ¬ p false 3 4 := fun t => c802 h _x11 _x8 t _x13 _x14 _x21
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p false 2 3 := fun t => c15189 h t _x4 h0 h1 _x13 _x18 _x11 _x21 _x19 _x1 _x2 _x3 _x8
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c115 h t h3 h5 _x28 _x30 h2
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c712 h h7 _x4 _x13 _x15 _x18 t
  have h9 : ¬ p false 1 5 := fun t => c342 h h7 _x2 _x15 _x18 _x8 t
  exact c7741 h _x21 h9 _x11 _x14 h1 _x4 h7 _x3 _x13 h0 h8
theorem c15191 (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p false 3 4 := fun t => c802 h h1 _x8 t h6 h3 h2
  have h8 : ¬ p false 1 4 := fun t => c824 h t _x8 h0 h2 h3 h6
  have h9 : ¬ p false 0 4 := fun t => c15190 h t h6 h0 h1 h2 h3 _x19 _x1 _x2 _x15 _x3 _x30 _x8 _x28
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c117 h h10 h5 t _x28 _x31 h4
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c6716 h _x34 _x35 h10 _x42 h5 _x39 _x32 h4 t _x31 _x23)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : ¬ p true 3 5 := fun t => c571 h _x27 h5 t _x31 _x30 h12
  have h15 : ¬ p false 0 5 := fun t => c324 h t _x2 h13 _x8 h1 h2
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : ¬ p false 0 6 := fun t => c334 h t _x2 h3 h16 _x8 h1
  have h18 : ¬ p false 4 6 := fun t => c810 h h1 _x8 h16 h3 h6 t
  exact c1018 h _x1 _x3 h15 h17 h8 h7 _x19 h18
theorem c15192 (_x31 : p true 1 5) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15188 h t _x19 _x1 _x2 _x3 _x27 _x30 _x37 _x8 _x28
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 2 5 := fun t => c33 h h2 h1 _x28 t h3 _x37
  have h5 : ¬ p true 2 6 := fun t => c243 h _x27 h2 _x37 _x30 _x28 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c81 h h2 t _x28 _x31 h3 _x37
  have h8 : ¬ p true 1 6 := fun t => c567 h _x27 h2 _x37 h3 _x31 t
  have h9 : ¬ p true 3 6 := fun t => c531 h _x27 h1 _x31 h3 _x37 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c15191 h t h9 h8 h7 _x31 h0 h4 _x19 _x1 _x2 h6 _x3 _x27 _x30 _x8 _x28)
  have h12 : ¬ p true 3 5 := fun t => c29 h h2 h1 _x28 h11 h3 t
  have h13 : ¬ p false 3 5 := fun t => c14741 h _x31 h3 h10 t h6 h11 h2 _x37 _x8 _x28
  exact c17 h h13 h12
theorem c15193 (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c342 h t _x2 _x15 _x18 _x8 _x10
  have h1 : ¬ p false 0 6 := fun t => c330 h t _x2 _x14 _x10 _x8 _x18
  have h2 : ¬ p false 4 6 := fun t => c822 h _x10 _x8 _x18 t _x13 _x14
  exact c1018 h _x1 _x3 h0 h1 _x9 _x16 _x19 h2
theorem c15194 (_x11 : ¬ p false 1 6) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h5 : ¬ p true 1 5 := fun t => c15192 h t _x19 _x1 _x2 h4 _x27 h3 h2 h1 h0
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 5 6 := fun t => c15188 h t _x19 _x1 _x2 h4 _x27 h3 h2 h1 h0
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 2 5 := fun t => c33 h h10 h9 h0 t h11 h2
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p true 2 6 := fun t => c243 h _x27 h10 h2 h3 h0 t
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h17 : ¬ p true 2 4 := fun t => c245 h _x27 h10 h2 t h0 h16
  have h18 : ¬ p true 3 5 := fun t => c575 h _x27 h10 t h11 h3 h16
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h21 : ¬ p false 3 4 := fun t => c804 h h6 h1 t h19 h15 h8
  have h22 : ¬ p false 1 4 := fun t => c816 h t h1 h20 h8 h15 h19
  have h23 : ¬ p false 3 6 := fun t => c15193 h t h22 h21 h19 h6 h13 _x19 _x1 _x2 h15 h4 h1
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c1230 h _x1 _x7 h22 _x11 h4 t h21 h23)
  have h26 : ¬ p true 0 2 := fun t => c195 h _x27 t h0 h3 h2 h24
  have h27 : ¬ p true 0 5 := fun t => c539 h t h9 h16 h24 h2 h11
  have h28 : ¬ p false 4 6 := fun t => c792 h h6 h1 h25 h19 t h8
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c1545 h h26 t h17 h14 h27 h5 h18 h7)
  have h30 : p true 4 6 := Classical.byContradiction (fun t => c20 h h28 t)
  exact c143 h _x27 h9 h0 h29 h2 h30
theorem c15195 (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c824 h t _x8 _x18 _x21 _x14 _x13
  exact c15193 h _x18 h0 _x16 _x13 _x10 _x14 _x19 _x1 _x2 _x15 _x3 _x8
theorem c15196 (_x13 : p false 2 4) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x8 : p false 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 3 4 := fun t => c802 h _x11 _x8 t _x13 _x14 _x21
  have h3 : ¬ p false 3 6 := fun t => c15195 h t h2 _x13 _x10 _x21 _x14 _x19 _x1 _x2 _x15 _x3 _x8
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c519 h _x27 h1 _x30 h0 t h4
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c338 h t _x2 _x15 _x11 _x8 h6
  have h8 : ¬ p false 0 6 := fun t => c334 h t _x2 _x14 h6 _x8 _x11
  have h9 : ¬ p false 4 6 := fun t => c810 h _x11 _x8 h6 _x14 _x13 t
  have h10 : ¬ p false 1 4 := fun t => c816 h t _x8 h6 _x21 _x15 _x13
  exact c1018 h _x1 _x3 h7 h8 h10 h2 _x19 h9
theorem c15197 (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c243 h _x27 h5 h3 h2 h1 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 2 5 := fun t => c33 h h5 h0 h1 t h9 h3
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p true 5 6 := fun t => c15188 h t _x19 _x1 _x2 h4 _x27 h2 h3 h8 h1
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p true 1 5 := fun t => c15192 h t _x19 _x1 _x2 h4 _x27 h2 h3 h8 h1
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c15194 h t _x19 _x1 _x2 _x27 _x29 _x7)
  have h17 : ¬ p false 2 4 := fun t => c15196 h t h16 h15 h13 h11 _x19 _x1 _x2 h7 h4 _x27 h2 h8
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c147 h _x27 h0 h1 h18 h3 t
  have h20 : ¬ p true 3 5 := fun t => c29 h h5 h0 h1 h18 h9 t
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h23 : ¬ p false 0 5 := fun t => c342 h t _x2 h7 h21 h8 h15
  have h24 : ¬ p false 0 6 := fun t => c330 h t _x2 h11 h15 h8 h21
  have h25 : ¬ p false 1 4 := fun t => c14744 h h22 h7 h0 h13 h18 h5 t _x29 _x7
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c1021 h _x1 h4 h23 h24 h25 h17 t _x19)
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c1019 h _x1 h4 h23 h24 h25 h17 _x19 t)
  exact c808 h h15 h8 h26 h27 h7 h11
theorem c15198 (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 3 5 := fun t => c515 h _x27 h2 h0 h1 t _x42
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 1 5 := fun t => c563 h _x27 h6 h1 h0 t _x42
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c15197 h t _x1 _x2 _x27 _x29 _x7)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 2 6 := fun t => c243 h _x27 h6 h1 h0 h10 t
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h15 : ¬ p false 3 6 := fun t => c818 h h8 h13 t h12 h14 h9
  have h16 : ¬ p false 1 6 := fun t => c814 h t h13 h4 h9 h14 h12
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : ¬ p true 0 2 := fun t => c195 h _x27 t h10 h0 h1 h17
  have h19 : ¬ p true 4 5 := fun t => c521 h h6 h2 h0 t _x42 h17
  have h20 : ¬ p true 0 5 := fun t => c517 h t h2 h0 h1 h17 _x42
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c1546 h h18 t _x34 h11 h20 h7 h3 h19)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h23 : ¬ p true 0 4 := fun t => c251 h _x27 t h0 h10 h21 h17
  have h24 : ¬ p false 1 4 := fun t => c90 h h22 _x2 h14 t h13 h4
  have h25 : ¬ p false 3 4 := fun t => c94 h h22 _x2 h14 t h13 h8
  have h26 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h27 : p false 2 3 := Classical.byContradiction (fun t => c1230 h _x1 _x7 h24 h16 h5 t h25 h15)
  exact c136 h h22 h26 h14 h27 h13 h8
theorem c15199 (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c243 h _x27 h5 h3 h2 h1 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p true 1 5 := fun t => c563 h _x27 h5 h3 h2 t _x42
  have h10 : ¬ p true 3 5 := fun t => c515 h _x27 h0 h2 h3 t _x42
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c15198 h t _x42 _x1 _x2 _x27 _x29 _x7)
  have h13 : ¬ p true 1 6 := fun t => c245 h _x27 h5 h3 h12 h1 t
  have h14 : ¬ p true 3 6 := fun t => c147 h _x27 h0 h1 h12 h3 t
  have h15 : ¬ p true 4 5 := fun t => c383 h _x27 h0 h1 h12 t _x42
  have h16 : ¬ p true 2 5 := fun t => c683 h _x27 h5 h3 h12 t _x42
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c1887 h h9 h16 h10 h15 h13 h6 h14 t)
  have h19 : ¬ p false 0 5 := fun t => c338 h t _x2 h7 h17 h8 h11
  have h20 : ¬ p true 0 5 := fun t => c385 h t h0 h1 h12 h18 _x42
  exact c5 h h19 h20
theorem c15203 (_x35 : p true 2 5) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c567 h _x27 _x24 _x37 t _x31 _x32
  have h1 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h2 : ¬ p true 0 2 := fun t => c101 h _x24 t _x35 _x31 _x30 _x37
  have h3 : ¬ p true 0 5 := fun t => c123 h t _x24 _x37 _x30 _x28 _x35
  have h4 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t _x35 _x28 _x32
  have h5 : ¬ p true 2 3 := fun t => c359 h _x27 _x24 t _x35 _x31 _x32
  exact c1543 h h2 h5 _x34 h1 h3 h4 h0 _x42
theorem c15204 (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x36 : ¬ p true 2 6) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p true 4 5 := fun t => c567 h _x27 h0 _x37 t _x31 h1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 0 6 := fun t => c638 h t _x2 h3 _x19 _x17 _x18
  have h7 : ¬ p false 0 4 := fun t => c660 h t _x2 h4 _x18 _x17 _x19
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c863 h _x3 h7 t h6 _x7 _x9 _x10 _x11)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h10 : ¬ p false 4 6 := fun t => c642 h h8 _x2 h3 t _x18 _x17
  have h11 : ¬ p true 2 3 := fun t => c261 h _x27 h9 _x37 t h5 h1
  have h12 : ¬ p true 3 5 := fun t => c599 h _x27 h9 _x37 t _x31 h1
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h14 : ¬ p true 0 2 := fun t => c201 h h0 t h5 h1 h13 _x37
  have h15 : ¬ p true 0 5 := fun t => c569 h t h0 _x37 h13 h1 _x31
  exact c1543 h h14 h11 _x34 _x36 h15 h12 h2 _x42
theorem c15205 (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 5 6 := fun t => c15199 h t _x1 _x2 _x27 _x29 _x7
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : ¬ p true 2 5 := fun t => c15203 h t h6 _x34 _x31 h5 h4 _x27 h2 h1 h0
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c15197 h t _x1 _x2 _x27 _x29 _x7)
  have h12 : ¬ p true 2 6 := fun t => c243 h _x27 h4 h1 h2 h0 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p false 1 5 := fun t => c818 h t h14 _x18 h13 h9 h11
  have h16 : ¬ p false 1 4 := fun t => c820 h t h14 _x18 h13 h8 h11
  have h17 : ¬ p false 3 4 := fun t => c13324 h _x18 h10 t h11 h8 h13 _x2 _x7
  have h18 : ¬ p false 3 5 := fun t => c15204 h t h16 h15 _x18 _x11 _x34 _x31 h5 h11 _x2 h12 h3 _x27 h1 _x7
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c1236 h _x1 _x7 h16 h15 h3 t h17 h18)
  have h21 : ¬ p true 0 4 := fun t => c599 h _x27 t h1 h19 _x31 h6
  have h22 : ¬ p false 0 4 := fun t => c632 h t _x2 h20 _x18 h10 h11
  exact c4 h h22 h21
theorem c15206 (_x33 : p true 2 3) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 5 6 := fun t => c15199 h t _x1 _x2 _x27 _x29 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c243 h _x27 h7 h5 h4 h3 t
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c816 h t h0 _x17 h2 h9 _x13
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 0 4 := fun t => c251 h _x27 t h4 h3 _x33 _x39
  have h13 : ¬ p true 4 6 := fun t => c143 h _x27 h11 h3 _x33 h5 t
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : ¬ p false 3 4 := fun t => c666 h h14 _x2 h9 h2 _x17 t
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c10895 h h14 h10 h6 _x7 h16 _x17 _x1 t h9 _x13 _x5)
  exact c628 h h14 _x2 h17 _x17 h2 h15
theorem c15207 (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : ¬ p false 3 6 := fun t => c15205 h t _x11 _x34 _x31 _x1 _x2 _x27 _x29 _x7
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c613 h _x27 t _x31 h1 h0 h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 2 := fun t => c195 h _x27 t h6 h1 h0 h3
  have h8 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h11 : ¬ p true 4 5 := fun t => c567 h _x27 h9 h0 t _x31 h10
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : ¬ p true 5 6 := fun t => c15199 h t _x1 _x2 _x27 _x29 _x7
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : ¬ p true 2 6 := fun t => c243 h _x27 h9 h0 h1 h6 t
  have h17 : ¬ p true 2 3 := fun t => c15206 h t _x17 h5 h3 h12 _x1 _x2 _x27 _x29 _x7
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c1543 h h7 h17 _x34 h16 h4 t h11 h13)
  have h20 : ¬ p true 0 4 := fun t => c599 h _x27 t h0 h19 _x31 h10
  have h21 : ¬ p true 4 6 := fun t => c527 h _x27 h15 _x31 h19 h0 t
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  exact c628 h h22 _x2 h18 _x17 h14 h23
theorem c15208 (_x11 : ¬ p false 1 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 5 6 := fun t => c15199 h t _x1 _x2 _x27 _x29 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c15197 h t _x1 _x2 _x27 _x29 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c243 h _x27 h9 h7 h6 h5 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h14 : ¬ p true 2 5 := fun t => c15203 h t h13 _x34 _x31 h1 h9 _x27 h6 h7 h5
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c15205 h t _x11 _x34 _x31 _x1 _x2 _x27 _x29 _x7
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c613 h _x27 t _x31 h6 h7 h17
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 3 5 := fun t => c15207 h t _x11 _x34 _x31 _x1 _x2 _x27 _x29 _x7
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h22 : ¬ p true 0 4 := fun t => c599 h _x27 t h7 h21 _x31 h13
  have h23 : ¬ p true 4 6 := fun t => c527 h _x27 h4 _x31 h21 h7 t
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h23)
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c6597 h h24 _x11 h20 h15 h11 t h2 h16 h25 h3 h19 h8 _x2)
  have h27 : ¬ p false 1 5 := fun t => c804 h t h12 h26 h0 h11 h2
  exact c13220 h h19 _x11 h11 _x1 h2 h3 h27 _x2 h26 h25 _x7
theorem c15210 (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 5 6 := fun t => c15199 h t _x1 _x2 _x27 _x29 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c15197 h t _x1 _x2 _x27 _x29 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c243 h _x27 h9 h7 h6 h5 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p true 3 6 := fun t => c267 h _x27 h4 h5 _x35 h0 t
  have h14 : ¬ p true 0 5 := fun t => c123 h t h9 h7 h6 h5 _x35
  have h15 : ¬ p true 0 4 := fun t => c31 h t h4 h5 _x35 h0 h7
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h19 : ¬ p false 1 5 := fun t => c818 h t h12 h16 h11 _x13 h3
  have h20 : ¬ p false 1 4 := fun t => c222 h h18 _x2 h11 h16 h12 t
  have h21 : ¬ p false 3 4 := fun t => c636 h h17 _x2 _x13 t h16 h2
  exact c1236 h _x1 _x7 h20 h19 h8 _x12 h21 _x17
theorem c15211 (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c818 h t _x8 _x18 _x15 _x13 _x19
  have h1 : ¬ p false 1 4 := fun t => c820 h t _x8 _x18 _x15 _x14 _x19
  exact c1236 h _x1 _x7 h1 h0 _x3 _x12 _x16 _x17
theorem c15212 (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15199 h t _x1 _x2 _x27 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15197 h t _x1 _x2 _x27 _x29 _x7)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c243 h _x27 h8 h6 h5 h4 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c15208 h t _x34 _x31 _x1 _x2 _x27 _x29 _x7)
  have h14 : ¬ p false 3 5 := fun t => c814 h h13 h11 t h2 h12 h10
  have h15 : ¬ p false 2 3 := fun t => c790 h h13 h11 t h12 h2 h1
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : ¬ p true 4 6 := fun t => c527 h _x27 h3 _x31 h16 h6 t
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h19 : ¬ p true 2 5 := fun t => c15210 h t h15 h14 h12 _x1 _x2 _x27 _x29 _x7
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c806 h h13 h11 t h2 h20 h10
  have h22 : ¬ p false 3 6 := fun t => c15211 h t h21 h20 h15 h14 h12 h2 _x1 h10 h7 h11 _x7
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p true 0 5 := fun t => c613 h _x27 t _x31 h5 h6 h23
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h26 : ¬ p false 1 4 := fun t => c458 h h25 _x2 h10 h13 t h2
  exact c10730 h _x7 _x2 h22 h21 h7 h18 h26 _x1 h15 h12 h25
theorem c15213 (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15199 h t _x1 _x2 _x27 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15197 h t _x1 _x2 _x27 _x29 _x7)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c243 h _x27 h8 h6 h5 h4 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c15212 h t _x31 _x1 _x2 _x27 _x29 _x7)
  have h13 : ¬ p true 1 6 := fun t => c245 h _x27 h8 h6 h12 h4 t
  have h14 : ¬ p true 3 6 := fun t => c147 h _x27 h3 h4 h12 h6 t
  have h15 : ¬ p true 0 5 := fun t => c125 h t h8 h6 h12 h4 _x31
  have h16 : ¬ p true 2 5 := fun t => c61 h h8 h3 _x31 t h12 h6
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h21 : ¬ p false 1 4 := fun t => c820 h t h11 h18 h10 h20 h2
  have h22 : ¬ p false 3 4 := fun t => c13324 h h18 h1 t h2 h20 h10 _x2 _x7
  have h23 : ¬ p false 1 5 := fun t => c342 h h19 _x2 h10 h18 h11 t
  have h24 : ¬ p false 3 5 := fun t => c338 h h19 _x2 h10 h17 h11 t
  have h25 : ¬ p false 2 3 := fun t => c324 h h19 _x2 t h11 h17 h1
  exact c1236 h _x1 _x7 h21 h23 h7 h25 h22 h24
theorem c15214 (_x12 : p false 2 3) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x31 : ¬ p true 1 5) (_x42 : ¬ p true 5 6) (_x19 : p false 4 5) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 3 6 := fun t => c818 h h2 _x8 t h1 h3 _x19
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c195 h _x27 t _x28 _x30 _x37 h5
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : ¬ p false 0 4 := fun t => c84 h t _x2 _x12 _x8 h2 _x19
  have h9 : ¬ p false 4 6 := fun t => c792 h h2 _x8 _x12 h3 t h7
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : ¬ p true 2 3 := fun t => c261 h _x27 h10 _x37 t _x28 _x32
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c10846 h _x42 h5 _x24 h10 _x37 h0 _x32 _x28 _x22 h11 _x34 t)
  have h14 : ¬ p true 4 5 := fun t => c539 h h13 _x22 _x32 h5 _x37 t
  have h15 : ¬ p true 3 5 := fun t => c593 h h13 h10 _x30 _x32 h5 t
  exact c1542 h h6 h12 _x34 h0 _x31 h15 h14 _x42
theorem c15215 (_x11 : ¬ p false 1 6) (_x34 : ¬ p true 2 4) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c15197 h t _x1 _x2 _x27 _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c243 h _x27 h6 h4 h3 h2 t
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c15213 h t _x1 _x2 _x27 _x29 _x7
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p false 3 6 := fun t => c818 h h10 h1 t h8 h11 h0
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c15199 h t _x1 _x2 _x27 _x29 _x7
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c804 h h10 h1 t h11 h8 h15
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h19 : ¬ p false 2 3 := fun t => c15214 h t h18 _x34 h9 h14 h0 h17 _x2 h6 _x27 h3 h4 h1 h2
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c1230 h _x1 _x7 t _x11 h5 h19 h16 h12)
  have h22 : ¬ p true 0 4 := fun t => c251 h _x27 t h3 h2 h20 h13
  have h23 : ¬ p false 0 4 := fun t => c464 h t _x2 h8 h15 h10 h21
  exact c4 h h23 h22
theorem c15216 (_x34 : ¬ p true 2 4) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c15213 h t _x1 _x2 _x27 _x29 _x7
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c15199 h t _x1 _x2 _x27 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c15197 h t _x1 _x2 _x27 _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c243 h _x27 h9 h7 h6 h5 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h14 : ¬ p false 3 6 := fun t => c818 h h1 h12 t h11 h13 h4
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c15215 h t _x34 _x1 _x2 _x27 _x29 _x7)
  have h17 : ¬ p false 0 4 := fun t => c460 h t _x2 h11 h16 h1 h4
  have h18 : ¬ p false 2 3 := fun t => c790 h h16 h12 t h13 h4 h3
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  exact c251 h _x27 h19 h6 h5 h20 h15
theorem c15217 (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c243 h _x27 h4 h2 h1 h0 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c15197 h t _x1 _x2 _x27 _x29 _x7)
  have h10 : ¬ p true 5 6 := fun t => c15199 h t _x1 _x2 _x27 _x29 _x7
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 1 5 := fun t => c15213 h t _x1 _x2 _x27 _x29 _x7
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c15216 h t _x1 _x2 _x27 _x29 _x7)
  have h15 : ¬ p true 1 6 := fun t => c245 h _x27 h4 h2 h14 h0 t
  have h16 : ¬ p true 3 6 := fun t => c147 h _x27 h8 h0 h14 h2 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : ¬ p false 0 4 := fun t => c460 h t _x2 h6 h17 h13 h9
  have h20 : ¬ p false 2 4 := fun t => c818 h h13 h7 h18 h6 t h9
  have h21 : ¬ p false 0 5 := fun t => c342 h t _x2 h6 h18 h7 h13
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h24 : ¬ p false 3 4 := fun t => c13790 h h9 h20 _x1 h13 h21 h17 h6 t h7 _x7
  have h25 : ¬ p false 1 4 := fun t => c14745 h h8 h11 h14 h22 h4 t _x29 _x7
  have h26 : ¬ p true 3 5 := fun t => c27 h h23 h8 h0 h14 h2 t
  have h27 : ¬ p true 2 5 := fun t => c123 h h23 h4 h2 h1 h0 t
  have h28 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h26)
  have h29 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h27)
  have h30 : ¬ p false 0 6 := fun t => c334 h t _x2 h29 h28 h7 h17
  have h31 : p false 4 6 := Classical.byContradiction (fun t => c1020 h _x1 h3 h21 h30 h25 h20 h24 t)
  have h32 : ¬ p false 2 3 := fun t => c794 h h17 h7 t h29 h9 h31
  have h33 : p true 2 3 := Classical.byContradiction (fun t => c12 h h32 t)
  have h34 : ¬ p true 4 6 := fun t => c143 h _x27 h8 h0 h33 h2 t
  have h35 : ¬ p true 4 5 := fun t => c23 h h23 h8 h0 h33 h2 t
  exact c1887 h h12 h27 h26 h35 h15 h5 h16 h34
theorem c15218 (_x31 : p true 1 5) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c563 h _x27 _x24 _x37 _x30 _x31 t
  have h3 : ¬ p true 4 5 := fun t => c567 h _x27 _x24 _x37 t _x31 _x32
  have h4 : ¬ p true 2 5 := fun t => c15203 h t _x32 _x34 _x31 h2 _x24 _x27 _x30 _x37 _x28
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h8 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 _x8 t h5 h1
  have h9 : ¬ p false 3 6 := fun t => c284 h _x2 _x1 _x8 t h5 h7
  have h10 : ¬ p false 0 4 := fun t => c13321 h h5 h6 h7 h1 t _x1 _x2 h8
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  exact c591 h _x27 h13 _x30 _x31 h11 h12
theorem c15219 (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x32 : p true 1 6) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 3 5 := fun t => c575 h _x27 _x24 t h2 _x30 _x32
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c64 h _x2 _x1 _x10 h4 t _x13
  have h6 : ¬ p false 5 6 := fun t => c280 h _x2 _x1 _x8 h4 t h1
  have h7 : ¬ p false 3 6 := fun t => c292 h _x2 _x1 _x10 h4 t h1
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h10 : ¬ p true 0 5 := fun t => c565 h t _x24 _x37 _x30 _x32 h8
  have h11 : ¬ p true 2 3 := fun t => c753 h _x30 _x28 t h9 h8 h2
  have h12 : ¬ p true 2 5 := fun t => c775 h _x30 _x28 t h8 h9 _x37
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h16 : ¬ p false 1 4 := fun t => c90 h h13 _x2 _x13 t _x8 h4
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c15007 h h1 h5 _x19 t _x1 h15 h6 h4 _x2 h13 h16 _x8)
  exact c136 h h13 h17 _x13 h14 _x8 _x10
theorem c15220 (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c15218 h t _x32 _x34 _x1 _x2 _x24 _x27 _x30 _x37 _x8 _x28
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c15219 h t h4 _x32 h0 _x1 _x2 _x24 _x27 _x30 _x37 _x8 _x28)
  have h6 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 _x8 t h5 h0
  have h7 : ¬ p false 4 6 := fun t => c412 h _x2 _x1 h4 h5 t h2
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h10 : ¬ p true 0 5 := fun t => c617 h _x27 t h8 _x37 _x30 _x32
  have h11 : ¬ p true 2 3 := fun t => c235 h _x27 _x24 t _x28 _x30 h9
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  exact c34 h h12 _x1 _x8 h13 h0 h5
theorem c15221 (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c15220 h t _x34 _x1 _x2 _x24 _x27 _x30 _x37 _x8 _x28
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c563 h _x27 _x24 _x37 _x30 _x31 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 _x8 t h6 h4
  have h8 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 h1 h6 t h2
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h11 : ¬ p true 4 6 := fun t => c571 h _x27 _x24 h9 _x31 _x30 t
  have h12 : ¬ p true 0 2 := fun t => c81 h _x24 t _x28 _x31 h10 _x37
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t h13 h2
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c613 h _x27 t _x31 _x30 _x37 h15
  have h17 : ¬ p true 0 1 := fun t => c531 h _x27 t _x31 h10 _x37 h15
  have h18 : ¬ p true 0 4 := fun t => c591 h _x27 t _x30 _x31 h9 h15
  exact c1149 h h17 h12 h18 h16 h0 h3 h11 h5
theorem c15222 (_x18 : p false 3 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 0 5 := fun t => c342 h t _x2 _x15 _x18 h1 h0
  have h3 : ¬ p false 4 6 := fun t => c164 h _x2 _x1 h1 _x18 t _x13
  have h4 : ¬ p false 0 4 := fun t => c162 h t _x1 h1 _x18 _x15 _x13
  have h5 : ¬ p false 3 5 := fun t => c292 h _x2 _x1 h0 t _x18 _x15
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h10 : ¬ p true 2 3 := fun t => c131 h h6 h8 _x30 _x28 t h9
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c13813 h _x30 h10 _x42 _x31 t _x40 h8 h6 _x32 _x27 _x29 _x28)
  exact c525 h _x24 h11 _x30 h7 _x42 h9
theorem c15223 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 1 5 := fun t => c15221 h t _x34 _x1 _x2 _x24 _x27 _x30 _x37 h0 _x28
  have h2 : ¬ p true 1 6 := fun t => c15220 h t _x34 _x1 _x2 _x24 _x27 _x30 _x37 h0 _x28
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 _x30 _x40 _x42
  have h7 : ¬ p false 3 6 := fun t => c15222 h t _x42 _x40 h1 h2 h3 _x1 _x2 h5 _x24 _x27 _x30 _x29 _x28
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c775 h _x30 _x28 t _x42 h8 _x37
  have h10 : ¬ p true 0 1 := fun t => c521 h _x24 t _x30 _x40 _x42 h8
  have h11 : ¬ p true 2 3 := fun t => c753 h _x30 _x28 t h8 _x42 _x40
  exact c1201 h h10 _x29 h1 h2 h6 h11 _x34 h9
theorem c15224 (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 1 5 := fun t => c15221 h t _x34 _x1 _x2 _x24 _x27 _x30 _x37 h0 _x28
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p true 1 6 := fun t => c15220 h t _x34 _x1 _x2 _x24 _x27 _x30 _x37 h0 _x28
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 5 6 := fun t => c15223 h t _x40 _x34 _x1 _x2 _x24 _x27 _x30 _x37 _x29 _x28
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 h0 t h8 h6
  have h10 : ¬ p false 0 4 := fun t => c414 h t _x1 h2 h8 h6 h4
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : ¬ p true 0 2 := fun t => c77 h _x24 t _x28 _x30 _x40 h11
  have h14 : ¬ p true 2 5 := fun t => c129 h h12 _x24 h11 t _x28 _x30
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1198 h t _x29 h1 h3 h13 _x34 h14 h5)
  have h17 : ¬ p false 3 6 := fun t => c284 h _x2 _x1 h0 t h8 h15
  have h18 : ¬ p true 3 6 := fun t => c519 h _x27 h16 _x30 _x40 h11 t
  exact c18 h h17 h18
theorem c15225 (_x34 : ¬ p true 2 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 1 6 := fun t => c15220 h t _x34 _x1 _x2 _x24 _x27 _x30 _x37 h2 _x28
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c15221 h t _x34 _x1 _x2 _x24 _x27 _x30 _x37 h2 _x28
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c15224 h t _x34 _x1 _x2 _x24 _x27 _x30 _x37 _x29 _x28
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 h2 t h9 h3
  have h11 : ¬ p false 5 6 := fun t => c428 h _x2 _x1 h5 t h9 h3
  have h12 : ¬ p false 4 6 := fun t => c412 h _x2 _x1 h7 h9 t h1
  have h13 : ¬ p false 0 5 := fun t => c418 h t _x1 h5 h1 h3 h9
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h18 : ¬ p true 0 1 := fun t => c515 h _x27 t _x30 _x37 h14 h15
  have h19 : ¬ p true 2 3 := fun t => c235 h _x27 _x24 t _x28 _x30 h16
  have h20 : ¬ p true 2 5 := fun t => c495 h _x27 h17 t _x28 _x30 h16
  exact c1197 h h18 _x29 h6 h4 h19 _x34 h20 h0
theorem c15226 (_x31 : p true 1 5) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 _x34 _x28 t
  have h1 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 5 6 := fun t => c563 h _x27 _x24 _x37 _x30 _x31 t
  have h4 : ¬ p true 0 5 := fun t => c125 h t _x24 _x37 _x34 _x28 _x31
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h6 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 _x8 t h5 h2
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c127 h t _x24 h7 _x31 _x28 _x34
  have h9 : ¬ p true 0 2 := fun t => c93 h _x24 t _x34 _x30 _x31 h7
  have h10 : ¬ p true 4 6 := fun t => c571 h _x27 _x24 h7 _x31 _x30 t
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1149 h t h9 h8 h4 h0 h1 h10 h3)
  have h13 : ¬ p true 3 6 := fun t => c147 h _x27 h12 _x28 _x34 _x37 t
  have h14 : ¬ p true 4 5 := fun t => c29 h _x24 h12 _x28 _x34 t h7
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  exact c512 h h11 _x1 _x8 h15 h5 h16
theorem c15227 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 _x34 _x28 t
  have h1 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h2 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 _x30 _x40 _x42
  have h3 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 _x40 _x42
  have h4 : ¬ p true 2 5 := fun t => c683 h _x27 _x24 _x37 _x34 t _x42
  have h5 : ¬ p true 2 3 := fun t => c671 h _x27 _x24 t _x34 _x40 _x42
  exact c1199 h h3 _x29 _x31 h0 h2 h5 h4 h1
theorem c15228 (_x18 : p false 3 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 5 := fun t => c342 h t _x2 _x15 _x18 _x8 _x10
  have h1 : ¬ p false 2 5 := fun t => c284 h _x2 _x1 _x8 _x18 _x21 t
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  exact c123 h h2 _x24 _x37 _x30 _x28 h3
theorem c15229 (_x25 : p true 0 4) (_x39 : p true 3 6) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c129 h _x25 _x24 _x38 t _x28 _x30
  have h1 : ¬ p true 2 3 := fun t => c251 h _x27 _x25 _x30 _x28 t _x39
  exact c1199 h _x22 _x29 _x31 _x32 _x23 h1 h0 _x36
theorem c15230 (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 _x34 _x28 t
  have h1 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h2 : ¬ p true 4 6 := fun t => c691 h _x27 _x24 _x38 _x35 _x34 t
  have h3 : ¬ p true 0 5 := fun t => c123 h t _x24 _x37 _x30 _x28 _x35
  exact c1149 h _x22 _x23 _x25 h3 h0 h1 h2 _x42
theorem c15231 (_x40 : p true 4 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c15225 h t _x1 _x2 _x24 _x27 _x30 _x37 _x29 _x28)
  have h2 : ¬ p true 1 5 := fun t => c15226 h t h1 _x1 _x2 _x24 _x27 _x30 _x37 h0 _x28
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 h1 _x28 t
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c15227 h t _x40 h2 h1 _x24 _x27 _x30 _x37 _x29 _x28
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 h0 t h9 h7
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c77 h _x24 t _x28 _x30 _x40 h11
  have h13 : ¬ p true 0 1 := fun t => c29 h _x24 t _x28 h1 _x40 h11
  have h14 : ¬ p false 3 6 := fun t => c15228 h t h9 h3 _x1 _x2 h7 _x24 _x30 _x37 h0 _x28
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c15229 h t h15 h13 h12 h11 h2 h4 h6 _x24 _x27 _x30 _x29 _x28
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p true 2 5 := fun t => c15230 h t h16 h13 h12 h11 h8 h1 _x24 _x27 _x30 _x37 _x28
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c1199 h h13 _x29 h2 h4 h12 t h18 h6)
  have h21 : ¬ p false 4 6 := fun t => c452 h h17 _x2 h19 h3 h5 t
  have h22 : ¬ p true 4 6 := fun t => c235 h _x27 _x24 h20 _x28 _x30 t
  exact c20 h h21 h22
theorem c15232 (_x18 : p false 3 6) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 _x34 _x28 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 5 := fun t => c342 h t _x2 _x15 _x18 h2 h0
  have h4 : ¬ p false 3 5 := fun t => c292 h _x2 _x1 h0 t _x18 _x15
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h7 : ¬ p true 0 1 := fun t => c27 h h5 t _x28 _x34 _x37 h6
  exact c13812 h h6 _x33 _x42 _x31 _x41 _x24 h7 _x25 _x34 h1 _x27 _x29
theorem c15233 (_x42 : p true 5 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15225 h t _x1 _x2 _x24 _x27 _x30 _x37 _x29 _x28)
  have h4 : ¬ p true 1 5 := fun t => c15226 h t h3 _x1 _x2 _x24 _x27 _x30 _x37 h2 _x28
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c15231 h t _x1 _x2 _x24 _x27 _x30 _x37 _x29 _x28
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c412 h _x2 _x1 h5 h7 t h1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c235 h _x27 _x24 t _x28 _x30 h9
  have h11 : ¬ p true 1 6 := fun t => c245 h _x27 _x24 _x37 h3 _x28 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c460 h t _x2 h1 h12 h5 h7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c683 h _x27 _x24 _x37 h3 t _x42
  have h16 : ¬ p false 3 6 := fun t => c15232 h t _x42 h10 h14 h9 h4 h3 _x1 _x2 h1 _x24 _x27 _x37 _x29 _x28
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c195 h _x27 t _x28 _x30 _x37 h17
  have h19 : ¬ p true 0 1 := fun t => c147 h _x27 t _x28 h3 _x37 h17
  exact c1199 h h19 _x29 h4 h11 h18 h10 h15 h0
theorem c15234 (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c243 h _x27 h4 h2 h1 h0 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15217 h t _x2 _x27 _x29 _x7)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c15225 h t h8 _x2 h4 _x27 h1 h2 _x29 h0)
  have h10 : ¬ p true 1 6 := fun t => c245 h _x27 h4 h2 h9 h0 t
  have h11 : ¬ p true 1 5 := fun t => c15226 h t h9 h8 _x2 h4 _x27 h1 h2 h7 h0
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p true 4 5 := fun t => c15231 h t h8 _x2 h4 _x27 h1 h2 _x29 h0
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c412 h _x2 h8 h12 h14 t h6
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c235 h _x27 h4 t h0 h1 h16
  have h18 : ¬ p true 5 6 := fun t => c15233 h t h8 _x2 h4 _x27 h1 h2 _x29 h0
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 3 5 := fun t => c280 h _x2 h8 h7 t h19 h6
  have h21 : ¬ p false 3 6 := fun t => c15228 h t h19 h12 h8 _x2 h6 h4 h1 h2 h7 h0
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h24 : ¬ p true 2 5 := fun t => c691 h _x27 h4 h22 t h9 h16
  have h25 : ¬ p true 0 2 := fun t => c195 h _x27 t h0 h1 h2 h23
  have h26 : ¬ p true 0 1 := fun t => c147 h _x27 t h0 h9 h2 h23
  exact c1199 h h26 _x29 h11 h10 h25 h17 h24 h5
theorem c15235 (_x4 : ¬ p false 0 4) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x20 : p false 4 6) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c878 h _x2 _x3 _x4 t _x7 _x9 _x10 _x11)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5107 h _x11 _x20 _x18 _x15 _x4 _x2 _x3 t _x14 _x19 _x21 _x7 _x12)
  exact c738 h h0 h1 _x19 _x13 _x12 _x18
theorem c15236 (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x7 : ¬ p false 1 2) (_x20 : p false 4 6) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c15235 h t _x11 _x12 _x20 _x9 _x10 _x14 _x19 _x21 _x13 _x18 _x2 _x15 _x3 _x7)
  have h1 : ¬ p false 0 5 := fun t => c708 h t h0 _x13 _x12 _x18 _x21
  have h2 : ¬ p false 0 6 := fun t => c722 h t h0 _x19 _x14 _x12 _x18
  exact c9409 h _x11 _x12 _x9 h1 h2 _x3 _x15 _x7 _x2 _x19 _x20
theorem c15237 (_x32 : p true 1 6) (_x31 : p true 1 5) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p false 0 2 := fun t => c15234 h t _x27 _x29 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c195 h _x27 h4 h1 h0 h2 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c81 h h8 h4 h1 _x31 t h2
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p true 2 6 := fun t => c243 h _x27 h8 h2 h0 h1 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p true 2 5 := fun t => c101 h h8 h4 t _x31 h0 h2
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c820 h t h11 h6 h13 h15 h10
  have h17 : ¬ p false 1 5 := fun t => c818 h t h11 h6 h13 _x13 h10
  have h18 : ¬ p true 5 6 := fun t => c563 h _x27 h8 h2 h0 _x31 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p true 4 6 := fun t => c201 h h8 h4 h1 _x32 t h2
  have h21 : ¬ p true 2 3 := fun t => c207 h _x27 h4 t h2 h0 _x32
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : ¬ p false 1 6 := fun t => c794 h t h11 h23 h15 h10 h22
  exact c15236 h h24 h23 _x7 h22 h16 h17 h15 h10 h19 _x13 h6 h3 h13 h7
theorem c15238 (_x31 : p true 1 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p false 0 2 := fun t => c15234 h t _x27 _x29 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c195 h _x27 h4 h1 h0 h2 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c243 h _x27 h8 h2 h0 h1 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p true 5 6 := fun t => c563 h _x27 h8 h2 h0 _x31 t
  have h13 : ¬ p true 4 5 := fun t => c81 h h8 h4 h1 _x31 t h2
  have h14 : ¬ p true 2 5 := fun t => c101 h h8 h4 t _x31 h0 h2
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h18 : ¬ p true 1 6 := fun t => c15237 h t _x31 _x13 _x27 _x29 _x7
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c790 h h19 h11 t _x13 h16 h15
  have h21 : ¬ p false 3 5 := fun t => c814 h h19 h11 t h16 _x13 h10
  have h22 : ¬ p false 3 4 := fun t => c806 h h19 h11 t h16 h17 h10
  exact c15211 h h6 h22 h17 h20 h21 _x13 h16 _x1 h10 h7 h11 _x7
theorem c15239 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p false 0 2 := fun t => c15234 h t _x27 _x29 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c195 h _x27 h5 h2 h1 h3 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c243 h _x27 h9 h3 h1 h2 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p true 1 5 := fun t => c15238 h t _x13 _x1 _x27 _x29 _x7
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c818 h h14 h12 h7 h11 _x13 t
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c431 h _x27 h5 h2 h1 h16 t
  have h18 : ¬ p true 3 5 := fun t => c77 h h9 h5 h2 h1 h16 t
  have h19 : ¬ p true 2 5 := fun t => c33 h h9 h0 h2 t h16 h3
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h23 : ¬ p false 3 4 := fun t => c804 h h14 h12 t _x13 h11 h20
  have h24 : ¬ p false 1 4 := fun t => c816 h t h12 h21 h20 h11 _x13
  have h25 : ¬ p false 4 6 := fun t => c822 h h14 h12 h7 t _x13 h22
  have h26 : p false 0 6 := Classical.byContradiction (fun t => c1028 h _x1 h4 h8 t h24 h23 h15 h25)
  have h27 : p true 4 6 := Classical.byContradiction (fun t => c20 h h25 t)
  have h28 : p false 0 5 := Classical.byContradiction (fun t => c1033 h _x1 h4 h8 t h24 h23 h15 h25)
  have h29 : ¬ p true 2 3 := fun t => c235 h _x27 h9 t h2 h1 h27
  have h30 : ¬ p false 2 3 := fun t => c372 h h26 h28 h14 h12 t h11
  exact c12 h h30 h29
theorem c15240 (_x31 : p true 1 5) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 1 6 := fun t => c245 h _x27 h0 _x37 h1 _x28 t
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 3 6 := fun t => c195 h _x27 h4 _x28 _x30 _x37 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c243 h _x27 h0 _x37 _x30 _x28 t
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p true 0 5 := fun t => c125 h t h0 _x37 h1 _x28 _x31
  have h10 : ¬ p true 4 5 := fun t => c81 h h0 h4 _x28 _x31 t _x37
  have h11 : ¬ p true 2 5 := fun t => c101 h h0 h4 t _x31 _x30 _x37
  have h12 : ¬ p true 3 5 := fun t => c93 h h0 h4 h1 _x30 _x31 t
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c1892 h h9 h11 h12 h10 h2 h7 h5 t)
  have h17 : ¬ p false 1 4 := fun t => c820 h t _x8 h6 h8 h15 h14
  have h18 : ¬ p false 3 4 := fun t => c806 h h3 _x8 t h14 h15 h8
  have h19 : ¬ p true 2 3 := fun t => c235 h _x27 h0 t _x28 _x30 h16
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c794 h h3 _x8 h20 h15 h14 t
  have h22 : ¬ p false 0 6 := fun t => c376 h t h13 h15 h20 _x8 h3
  exact c1030 h _x1 _x2 _x3 h22 h17 _x13 h18 h21
theorem c15241 (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : p false 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1031 h _x1 _x2 _x3 t _x9 _x13 _x16 _x19)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c1036 h _x1 _x2 _x3 t _x9 _x13 _x16 _x19)
  exact c372 h h0 h1 _x10 _x8 _x12 _x15
theorem c15242 (_x16 : p false 3 4) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 0 5 := fun t => c13847 h _x14 _x1 _x3 _x10 _x13 h0 t _x11 _x15 _x27 _x16 _x8 _x28
  have h2 : ¬ p false 4 6 := fun t => c808 h _x10 _x8 _x16 t _x15 _x14
  exact c12241 h _x16 _x2 _x11 _x18 h1 _x3 _x14 _x15 _x10 _x1 h2 _x8
theorem c15243 (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h5 : ¬ p false 0 2 := fun t => c15234 h t _x27 _x29 _x7
  have h6 : ¬ p false 2 4 := fun t => c15239 h t _x1 _x27 _x29 _x7
  have h7 : ¬ p true 1 5 := fun t => c15240 h t h6 _x1 h5 h4 _x27 h3 h2 h1 h0
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h11 : ¬ p true 1 6 := fun t => c245 h _x27 h9 h2 h10 h0 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h15 : ¬ p true 3 6 := fun t => c195 h _x27 h14 h0 h3 h2 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p true 2 6 := fun t => c243 h _x27 h9 h2 h3 h0 t
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h20 : ¬ p true 5 6 := fun t => c15227 h t h19 h7 h10 h9 _x27 h3 h2 _x29 h0
  have h21 : ¬ p true 3 5 := fun t => c77 h h9 h14 h0 h3 h19 t
  have h22 : ¬ p true 2 5 := fun t => c33 h h9 h13 h0 t h19 h2
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h21)
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h26 : ¬ p false 1 4 := fun t => c14744 h h24 h18 h13 h23 h10 h9 t _x29 _x7
  have h27 : ¬ p false 3 4 := fun t => c15242 h t h25 h8 h12 h6 _x1 h16 h5 h18 h4 _x27 h1 h0
  have h28 : ¬ p false 2 3 := fun t => c15241 h h27 t h26 _x19 h8 h6 _x1 h5 h18 h4 h1
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c12 h h28 t)
  have h30 : ¬ p true 4 6 := fun t => c143 h _x27 h13 h0 h29 h2 t
  have h31 : ¬ p true 0 5 := fun t => c23 h t h13 h0 h29 h2 h19
  exact c1907 h h31 h7 h22 h21 h11 h17 h15 h30
theorem c15244 (_x42 : p true 5 6) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c15240 h t _x13 _x1 _x2 _x3 _x27 _x30 _x37 _x8 _x28
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 1 6 := fun t => c245 h _x27 h1 _x37 h2 _x28 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p true 3 6 := fun t => c195 h _x27 h6 _x28 _x30 _x37 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c243 h _x27 h1 _x37 _x30 _x28 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p true 4 5 := fun t => c431 h _x27 h6 _x28 _x30 t _x42
  have h12 : ¬ p true 2 5 := fun t => c683 h _x27 h1 _x37 h2 t _x42
  have h13 : ¬ p true 3 5 := fun t => c635 h _x27 h6 h2 _x37 t _x42
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c1887 h h0 h12 h13 h11 h3 h9 h7 t)
  have h16 : ¬ p true 0 5 := fun t => c15148 h _x42 h13 t h6 h11 h7 h5 h2 _x27 _x30 _x28
  have h17 : ¬ p false 1 4 := fun t => c820 h t _x8 h8 h10 h14 _x19
  have h18 : ¬ p false 3 4 := fun t => c806 h h4 _x8 t _x19 h14 h10
  have h19 : ¬ p true 2 3 := fun t => c235 h _x27 h1 t _x28 _x30 h15
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : ¬ p false 0 6 := fun t => c376 h t h20 h14 h21 _x8 h4
  have h23 : ¬ p false 4 6 := fun t => c794 h h4 _x8 h21 h14 _x19 t
  exact c1030 h _x1 _x2 _x3 h22 h17 _x13 h18 h23
theorem c15245 (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h5 : ¬ p false 0 2 := fun t => c15234 h t _x27 _x29 _x7
  have h6 : ¬ p false 2 4 := fun t => c15239 h t _x1 _x27 _x29 _x7
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c15243 h t _x1 _x27 _x29 _x7)
  have h8 : ¬ p true 5 6 := fun t => c15244 h t h7 h6 _x1 h5 h4 _x27 h3 h2 h1 h0
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c15240 h t h6 _x1 h5 h4 _x27 h3 h2 h1 h0
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h14 : ¬ p true 1 6 := fun t => c245 h _x27 h12 h2 h13 h0 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h18 : ¬ p true 3 6 := fun t => c195 h _x27 h17 h0 h3 h2 t
  have h19 : ¬ p true 2 6 := fun t => c243 h _x27 h12 h2 h3 h0 t
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p true 4 5 := fun t => c33 h h12 h16 h0 _x35 t h2
  have h22 : ¬ p true 3 5 := fun t => c49 h h12 h16 h3 h13 _x35 t
  have h23 : ¬ p true 0 5 := fun t => c123 h t h12 h2 h3 h0 _x35
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c1897 h h23 h10 h22 h21 h14 h19 h18 t)
  have h27 : ¬ p false 1 4 := fun t => c14744 h h24 h20 h16 h9 h13 h12 t _x29 _x7
  have h28 : ¬ p true 2 3 := fun t => c235 h _x27 h12 t h0 h3 h26
  have h29 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h28)
  have h30 : ¬ p false 4 6 := fun t => c798 h h11 h1 h29 h20 t h7
  have h31 : ¬ p false 3 4 := fun t => c860 h h15 h11 h7 t h29 h20
  have h32 : ¬ p false 0 6 := fun t => c372 h t h25 h11 h1 h29 h20
  exact c1030 h _x1 h5 h4 h32 h27 h6 h31 h30
theorem c15246 (_x12 : p false 2 3) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 4 6 := fun t => c798 h _x10 _x8 _x12 _x15 t _x19
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1030 h _x1 _x2 _x3 t _x9 _x13 _x16 h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c12239 h _x11 _x2 _x8 _x21 _x16 _x12 t _x17 _x3 _x15 _x1 h0)
  exact c372 h h1 h2 _x10 _x8 _x12 _x15
theorem c15247 (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 2 6 := fun t => c243 h _x27 h0 _x37 _x30 _x28 t
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p true 1 6 := fun t => c245 h _x27 h0 _x37 h3 _x28 t
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h7 : ¬ p false 3 4 := fun t => c806 h h5 _x8 t _x19 h6 h2
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 3 6 := fun t => c195 h _x27 h8 _x28 _x30 _x37 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c820 h t _x8 h10 h2 h6 _x19
  have h12 : ¬ p true 5 6 := fun t => c15244 h t _x19 _x13 _x1 _x2 _x3 _x27 _x30 _x37 _x8 _x28
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p true 1 5 := fun t => c15240 h t _x13 _x1 _x2 _x3 _x27 _x30 _x37 _x8 _x28
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h17 : ¬ p true 3 5 := fun t => c77 h h0 h8 _x28 _x30 _x40 t
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c15246 h t h18 h7 h11 h13 _x19 h15 h5 _x13 _x1 _x2 h2 _x3 _x8
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c143 h _x27 h16 _x28 h20 _x37 t
  have h22 : ¬ p true 0 5 := fun t => c23 h t h16 _x28 h20 _x37 _x40
  exact c1907 h h22 h14 _x35 h17 h4 h1 h9 h21
theorem c15248 (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 4 6 := fun t => c798 h _x10 _x8 _x12 _x15 t _x19
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1030 h _x1 _x2 _x3 t _x9 _x13 _x16 h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c1035 h _x1 _x2 _x3 t _x9 _x13 _x16 h0)
  exact c372 h h1 h2 _x10 _x8 _x12 _x15
theorem c15249 (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p false 0 2 := fun t => c15234 h t _x27 _x29 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c195 h _x27 h4 h1 h0 h2 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c243 h _x27 h8 h2 h0 h1 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p false 2 4 := fun t => c15239 h t _x1 _x27 _x29 _x7
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c245 h _x27 h8 h2 h14 h1 t
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p true 1 5 := fun t => c15240 h t h13 _x1 h3 h7 _x27 h0 h2 h11 h1
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c15243 h t _x1 _x27 _x29 _x7)
  have h20 : ¬ p true 2 5 := fun t => c15245 h t _x1 _x27 _x29 _x7
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 1 4 := fun t => c820 h t h11 h6 h10 h21 h19
  have h23 : ¬ p false 3 4 := fun t => c806 h h16 h11 t h19 h21 h10
  have h24 : ¬ p true 4 5 := fun t => c15247 h t h20 h19 h13 _x1 h3 h7 _x27 h0 h2 h11 h1
  have h25 : ¬ p false 2 3 := fun t => c15248 h t h23 h22 h19 h18 h13 _x1 h3 h10 h7 h11
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h27 : ¬ p true 4 6 := fun t => c143 h _x27 h12 h1 h26 h2 t
  have h28 : p true 3 5 := Classical.byContradiction (fun t => c1887 h h17 h20 t h24 h15 h9 h5 h27)
  have h29 : p true 0 5 := Classical.byContradiction (fun t => c1902 h t h17 h20 h24 h15 h9 h5 h27)
  exact c75 h h29 h4 h1 h0 h2 h28
theorem c15250 (_x31 : p true 1 5) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15249 h t _x27 _x29 _x7)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p false 0 2 := fun t => c15234 h t _x27 _x29 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c195 h _x27 h5 h2 h1 h3 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c243 h _x27 h9 h3 h1 h2 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p true 5 6 := fun t => c563 h _x27 h9 h3 h1 _x31 t
  have h14 : ¬ p true 4 5 := fun t => c81 h h9 h5 h2 _x31 t h3
  have h15 : ¬ p true 2 5 := fun t => c101 h h9 h5 t _x31 h1 h3
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h19 : ¬ p false 0 4 := fun t => c512 h t h0 h12 h7 h16 h17
  have h20 : ¬ p false 0 5 := fun t => c282 h t h0 h12 h7 h11 h18
  have h21 : ¬ p false 1 4 := fun t => c820 h t h12 h7 h11 h18 h17
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h24 : ¬ p true 3 5 := fun t => c79 h h22 h5 h2 _x31 t h3
  have h25 : ¬ p true 2 4 := fun t => c125 h h23 h9 h3 t h2 _x31
  have h26 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h24)
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  have h28 : ¬ p false 0 6 := fun t => c278 h t h0 h12 h26 h18 h11
  have h29 : ¬ p false 1 5 := fun t => c818 h t h12 h7 h11 h27 h17
  have h30 : ¬ p false 1 6 := fun t => c814 h t h12 h26 h17 h27 h11
  exact c863 h h8 h19 h20 h28 _x7 h21 h29 h30
theorem c15251 (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c276 h _x5 _x1 _x8 t _x15 _x21
  have h1 : ¬ p false 2 5 := fun t => c282 h _x5 _x1 _x8 _x18 _x15 t
  exact c1486 h _x2 _x7 h0 h1 _x4 _x9 _x16 _x19
end A5.SevenCert
