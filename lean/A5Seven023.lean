import A5Seven022
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c5181 (_x34 : p true 2 4) (_x3 : p false 0 3) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c315 h _x27 _x23 _x28 _x31 _x38 t
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 _x28 _x29 _x38 t
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c5180 h t _x34 _x3 _x31 h1 _x27 _x37 _x9 _x21 _x28 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 h3
  have h5 : ¬ p true 0 3 := fun t => c97 h t _x23 _x34 h3 _x31 _x29
  have h6 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 h3 _x34
  have h7 : ¬ p true 1 6 := fun t => c447 h _x27 _x23 _x34 h3 _x31 t
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c1143 h h6 h5 h4 t h7 h0 _x41 h2)
  have h10 : ¬ p false 2 6 := fun t => c174 h _x3 h8 _x9 h1 t _x12
  have h11 : ¬ p true 2 6 := fun t => c379 h _x27 h9 _x38 _x29 _x28 t
  exact c15 h h10 h11
theorem c5182 (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x20 : p false 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1857 h _x25 _x30 _x34 _x37 t _x36 _x39 _x42)
  have h2 : ¬ p false 2 5 := fun t => c676 h h0 _x3 _x12 t _x21 _x20
  have h3 : ¬ p true 2 5 := fun t => c335 h _x27 _x23 t _x38 _x29 h1
  exact c14 h h2 h3
theorem c5183 (_x3 : p false 0 3) (_x31 : p true 1 5) (_x6 : ¬ p false 0 6) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 3 6 := fun t => c315 h h1 _x23 h0 _x31 _x38 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c5178 h t _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c311 h h1 _x23 h0 _x29 _x38 t
  have h7 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c5181 h t _x3 _x31 h4 h1 _x37 h8 _x21 h0 _x12 _x29 _x23 _x38
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c672 h t _x3 _x12 h10 h5 _x21
  have h12 : ¬ p false 1 5 := fun t => c828 h t h8 h10 _x12 h3 _x21
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : ¬ p true 2 6 := fun t => c379 h h1 h13 _x38 _x29 h0 t
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c5182 h t h14 h9 _x3 h2 h5 h6 h1 _x37 h7 _x21 _x12 _x29 _x23 _x38)
  have h17 : ¬ p true 4 5 := fun t => c73 h h16 _x23 h0 _x29 _x38 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c1837 h h7 h9 _x37 h17 t h14 h2 h6)
  have h20 : ¬ p false 0 4 := fun t => c5082 h _x3 h10 t h18 _x31 _x21 h0 _x12 _x29 _x23 _x38
  have h21 : ¬ p false 0 2 := fun t => c640 h _x3 t h10 h18 _x21 h3
  have h22 : ¬ p false 1 3 := fun t => c800 h h8 t _x12 h15 _x21 h18
  have h23 : ¬ p true 2 5 := fun t => c335 h h1 _x23 t _x38 _x29 h19
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c869 h h21 h20 h11 _x6 _x7 h22 h12 t)
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  exact c842 h h24 h8 h18 h25 _x12 h3
theorem c5184 (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x6 : ¬ p false 0 6) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 3 := fun t => c5183 h t _x31 _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c363 h h3 h5 _x38 _x31 h2 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p false 1 3 := fun t => c800 h h1 t _x12 h7 _x21 h8
  have h10 : ¬ p true 3 6 := fun t => c315 h h3 _x23 h2 _x31 _x38 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p true 4 6 := fun t => c5178 h t _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p true 5 6 := fun t => c311 h h3 _x23 h2 _x29 _x38 t
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c1837 h h0 _x34 _x37 _x40 t h6 h10 h14)
  have h18 : ¬ p true 2 5 := fun t => c335 h h3 _x23 t _x38 _x29 h17
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c834 h t h1 h15 _x12 h19 _x21
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5104 h h7 h13 _x12 h11 _x6 h4 h16 t h19 h15 h8 _x21 _x7)
  have h22 : ¬ p false 0 2 := fun t => c624 h h21 t _x12 h15 h13 _x21
  have h23 : ¬ p false 0 4 := fun t => c716 h h21 t h15 _x12 h7 _x21
  exact c5094 h h9 h20 h23 h22 h11 h13 _x6 h4 h19 _x7 _x12
theorem c5185 (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x6 : ¬ p false 0 6) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 0 3 := fun t => c5183 h t _x31 _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c363 h h1 h3 _x38 _x31 h0 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c315 h h1 _x23 h0 _x31 _x38 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 4 6 := fun t => c5178 h t _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p true 5 6 := fun t => c311 h h1 _x23 h0 _x29 _x38 t
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c5184 h t _x40 _x31 _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h16 : ¬ p true 0 4 := fun t => c127 h t h3 _x38 _x31 h0 h15
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c1847 h h16 h12 _x37 _x40 t h4 h6 h10)
  have h19 : ¬ p false 0 5 := fun t => c716 h t h17 h11 _x12 h5 _x21
  have h20 : ¬ p false 0 2 := fun t => c632 h h17 t _x12 h7 _x21 h14
  have h21 : ¬ p true 2 5 := fun t => c335 h h1 _x23 t _x38 _x29 h18
  have h22 : ¬ p false 2 5 := fun t => c5084 h h13 _x6 h9 t h5 h20 h19 h7 h2 h14 _x21 _x7 _x12
  exact c14 h h22 h21
theorem c5186 (_x31 : p true 1 5) (_x6 : ¬ p false 0 6) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 5 6 := fun t => c311 h h1 _x23 h0 _x29 _x38 t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c315 h h1 _x23 h0 _x31 _x38 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c5183 h t _x31 _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c363 h h1 h9 _x38 _x31 h0 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c836 h t h5 h3 _x12 h11 _x21
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c5185 h t _x31 _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h14 : ¬ p true 0 4 := fun t => c73 h t _x23 h0 _x29 _x38 h13
  have h15 : ¬ p true 2 4 := fun t => c97 h h9 _x23 t h13 _x31 _x29
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c1857 h h14 h4 h15 _x37 t h10 h6 h2)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h19 : ¬ p false 0 5 := fun t => c716 h t h16 h3 _x12 h11 _x21
  have h20 : ¬ p true 2 5 := fun t => c335 h h1 _x23 t _x38 _x29 h17
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c834 h t h5 h3 _x12 h21 _x21
  have h23 : ¬ p false 1 3 := fun t => c824 h h5 t h7 _x21 h21 h18
  have h24 : ¬ p false 0 2 := fun t => c654 h h16 t h21 _x21 h7 h3
  exact c874 h h24 h8 h19 _x6 _x7 h23 h12 h22
theorem c5188 (_x34 : ¬ p true 2 4) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 4 6 := fun t => c5178 h t _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c5186 h t _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c836 h h8 h6 h0 _x12 t _x21
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c379 h h4 t _x38 _x29 h3 h10
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c624 h h12 t _x12 h0 h2 _x21
  have h14 : ¬ p true 5 6 := fun t => c311 h h4 _x23 h3 _x29 _x38 t
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c1790 h h5 _x34 _x37 h1 h11 h7 t h14)
  have h17 : ¬ p false 3 6 := fun t => c828 h h8 h6 h15 _x12 t _x21
  have h18 : ¬ p false 1 3 := fun t => c792 h h8 t _x12 h15 h2 _x21
  have h19 : ¬ p true 1 6 := fun t => c335 h h4 _x23 h16 _x38 _x29 t
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 3 5 := fun t => c854 h h20 h8 t _x12 h15 h2
  have h22 : ¬ p false 2 5 := fun t => c834 h h20 h6 h0 _x12 t _x21
  exact c1424 h h13 _x7 h22 h9 _x3 h18 h21 h17
theorem c5189 (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 0 5 := fun t => c379 h _x27 t _x38 _x29 h0 h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c624 h h3 t _x12 _x16 _x20 _x21
  have h5 : ¬ p false 2 5 := fun t => c834 h _x11 _x9 _x16 _x12 t _x21
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c279 h _x27 t _x29 _x38 h6 h1
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c542 h h3 h8 _x11 _x20 _x16 t
  have h10 : ¬ p false 3 6 := fun t => c516 h h3 h8 _x9 _x16 t _x21
  have h11 : ¬ p false 1 3 := fun t => c504 h h3 h8 t _x16 _x20 _x21
  exact c1424 h h4 _x7 h5 _x15 _x3 h11 h9 h10
theorem c5190 (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c5186 h t _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c836 h h6 h4 h2 _x12 t _x21
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c379 h h1 t _x38 _x29 h0 h8
  have h10 : ¬ p true 4 6 := fun t => c5178 h t _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 5 6 := fun t => c311 h h1 _x23 h0 _x29 _x38 t
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c5188 h t _x3 _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h15 : ¬ p false 1 6 := fun t => c5189 h t _x3 h7 h11 h1 h2 h4 _x21 _x7 _x12 _x29 _x38
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c335 h h1 _x23 t _x38 _x29 h16
  have h18 : ¬ p true 0 4 := fun t => c233 h t h13 _x29 h16 h8 h14
  exact c1800 h h18 h3 _x37 h10 h9 h5 h17 h12
theorem c5191 (_x6 : ¬ p false 0 6) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 5 6 := fun t => c311 h h4 _x23 h3 _x29 _x38 t
  have h6 : ¬ p true 4 6 := fun t => c5178 h t _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c5186 h t _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c836 h h9 h2 h0 _x12 t _x21
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c379 h h4 t _x38 _x29 h3 h11
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c5190 h t _x6 _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h15 : ¬ p false 0 1 := fun t => c536 h h14 t h9 _x21 h7 h0
  have h16 : ¬ p false 3 6 := fun t => c582 h h13 h14 t h7 h2 h9
  have h17 : ¬ p false 2 4 := fun t => c672 h h13 h14 _x12 t h7 _x21
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h21 : ¬ p true 2 5 := fun t => c279 h h4 h18 _x29 _x38 t h11
  have h22 : ¬ p true 0 4 := fun t => c255 h h4 t h20 h3 _x29 h19
  exact c1800 h h22 h1 _x37 h6 h12 h8 h21 h5
theorem c5192 (_x35 : ¬ p true 2 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x6 : p false 0 6) (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 1 5 := fun t => c562 h _x6 _x3 h0 _x9 t _x21
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c315 h _x27 _x23 _x28 h2 _x38 t
  have h4 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 _x28 _x29 _x38 t
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : ¬ p false 0 4 := fun t => c714 h _x6 t h0 _x12 h5 _x21
  have h7 : ¬ p false 2 4 := fun t => c682 h _x6 _x3 h0 t h5 _x21
  have h8 : ¬ p false 1 6 := fun t => c834 h t _x9 h0 _x12 h5 _x21
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h12 : ¬ p true 4 5 := fun t => c73 h h9 _x23 _x28 _x29 _x38 t
  have h13 : ¬ p true 2 3 := fun t => c257 h _x27 h9 h10 t _x29 h11
  have h14 : ¬ p true 0 3 := fun t => c127 h h9 t _x38 h2 _x28 h10
  have h15 : ¬ p true 0 5 := fun t => c135 h t h9 h10 _x28 _x29 _x38
  exact c1693 h h14 h13 _x37 h3 h15 _x35 h12 h4
theorem c5193 (_x3 : p false 0 3) (_x27 : p true 0 6) (_x6 : p false 0 6) (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 1 5 := fun t => c562 h _x6 _x3 h0 _x9 t _x21
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c5192 h t _x3 _x27 _x6 _x37 _x9 _x21 _x28 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 1 6 := fun t => c335 h _x27 _x23 h3 _x38 _x29 t
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c564 h t _x3 h0 _x9 h5 _x21
  have h7 : ¬ p false 2 4 := fun t => c238 h _x6 _x3 _x12 t _x9 h5
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h10 : ¬ p true 4 6 := fun t => c491 h _x27 h8 h2 _x28 h9 t
  exact c5181 h h9 _x3 h2 h10 _x27 _x37 _x9 _x21 _x28 _x12 _x29 _x23 _x38
theorem c5194 (_x34 : p true 2 4) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c29 h _x24 _x22 _x28 _x34 t _x38
  have h1 : ¬ p true 0 4 := fun t => c127 h t _x24 _x38 _x31 _x28 _x34
  exact c1847 h h1 _x30 _x37 h0 _x32 _x36 _x39 _x42
theorem c5195 (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x6 : p false 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 _x28 _x29 _x38 t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 3 6 := fun t => c315 h _x27 _x23 _x28 _x31 _x38 t
  have h4 : ¬ p true 2 6 := fun t => c363 h _x27 _x24 _x38 _x31 _x28 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 0 1 := fun t => c170 h _x6 t h2 h1 _x12 h5
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c5194 h t h7 h4 h3 _x31 _x32 _x24 h0 _x37 _x30 _x28 _x38
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c1837 h _x30 h8 _x37 t _x32 h4 h3 h0)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c1857 h t _x30 h8 _x37 _x32 h4 h3 h0)
  exact c73 h h10 _x23 _x28 _x29 _x38 h9
theorem c5196 (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c5191 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : ¬ p false 0 3 := fun t => c5193 h t _x27 h3 _x37 h2 _x21 h0 _x12 _x29 _x23 _x38
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : ¬ p true 1 5 := fun t => c5195 h t _x32 h5 _x27 h3 _x37 h1 h0 _x12 _x29 _x23 _x38
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p true 4 6 := fun t => c5174 h h8 t _x27 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h11 : ¬ p false 2 6 := fun t => c836 h h9 h2 h6 _x12 t _x21
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  exact c5189 h h7 h4 h11 h12 _x27 h6 h2 _x21 _x7 _x12 _x29 _x38
theorem c5197 (_x31 : ¬ p true 1 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c5196 h t _x27 _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 2 5 := fun t => c335 h _x27 _x23 t _x38 _x29 h0
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c5191 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : ¬ p true 4 6 := fun t => c5174 h _x31 t _x27 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h10 : ¬ p false 2 6 := fun t => c836 h h8 h6 h4 _x12 t _x21
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : ¬ p false 0 5 := fun t => c730 h h3 t h2 _x12 h4 h11
  have h14 : ¬ p true 0 5 := fun t => c379 h _x27 t _x38 _x29 h7 h12
  exact c5 h h13 h14
theorem c5198 (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c5191 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 0 3 := fun t => c5193 h t _x27 h0 _x37 h3 _x21 h4 _x12 _x29 _x23 _x38
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c5196 h t _x27 _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 2 5 := fun t => c335 h _x27 _x23 t _x38 _x29 h7
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c714 h h0 t h1 _x12 h9 _x21
  have h11 : ¬ p false 1 6 := fun t => c834 h t h3 h1 _x12 h9 _x21
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : ¬ p true 4 5 := fun t => c73 h h12 _x23 h4 _x29 _x38 t
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c622 h h0 t _x12 h1 h14 _x21
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c5197 h t _x27 _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h17 : ¬ p true 3 6 := fun t => c315 h _x27 _x23 h4 h16 _x38 t
  have h18 : ¬ p true 2 6 := fun t => c363 h _x27 h6 _x38 h16 h4 t
  have h19 : ¬ p true 4 6 := fun t => c573 h h12 h6 _x38 h16 h7 t
  have h20 : ¬ p true 2 4 := fun t => c127 h h12 h6 _x38 h16 h4 t
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h25 : ¬ p false 0 5 := fun t => c738 h h0 t h14 h24 _x12 h21
  exact c5107 h h11 h23 h21 h22 h10 h15 h5 h25 h9 h14 _x21 _x7 _x12
theorem c5200 (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 _x28 _x29 _x38 t
  have h1 : ¬ p true 2 4 := fun t => c5055 h _x25 _x29 _x28 _x6 _x12 _x23 _x38 _x15 t _x31
  exact c1838 h _x30 h1 _x37 h0 _x27 _x36 _x39 _x42
theorem c5201 (_x32 : p true 1 6) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 0 1 := fun t => c170 h _x6 t h0 h1 _x12 _x15
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p true 3 6 := fun t => c319 h _x26 _x23 _x28 _x32 t _x38
  have h5 : ¬ p true 5 6 := fun t => c321 h _x24 _x23 _x28 _x32 t _x38
  have h6 : ¬ p true 0 4 := fun t => c5200 h t h5 h4 _x36 _x15 _x31 _x27 _x6 _x37 _x30 _x28 _x12 _x29 _x23 _x38
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c1858 h h6 _x30 t _x37 _x27 _x36 h4 h5)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c1848 h h6 _x30 _x37 t _x27 _x36 h4 h5)
  exact c29 h _x24 h3 _x28 h7 h8 _x38
theorem c5202 (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c1851 h _x25 _x30 _x37 t _x27 _x32 _x36 _x39)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1861 h _x25 _x30 t _x37 _x27 _x32 _x36 _x39)
  exact c97 h _x24 _x23 h1 h0 _x31 _x29
theorem c5203 (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c5202 h t _x25 _x32 _x24 _x36 _x31 _x27 _x37 _x30 _x29 _x23)
  have h1 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 _x28 _x29 h0 t
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c1860 h _x25 _x30 t _x37 _x27 _x32 _x36 h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c1850 h _x25 _x30 _x37 t _x27 _x32 _x36 h1)
  exact c29 h _x24 _x22 _x28 h2 h3 _x38
theorem c5204 (_x24 : p true 0 3) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 0 1 := fun t => c170 h _x6 t h0 h1 _x12 _x15
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c5201 h t _x24 _x26 _x36 _x15 _x31 _x27 _x6 _x37 _x30 _x28 _x12 _x29 _x23 _x38
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c5203 h t h4 _x24 _x26 _x36 h3 _x31 _x27 _x37 _x30 _x28 _x29 _x23 _x38)
  have h6 : ¬ p true 4 5 := fun t => c73 h h5 _x23 _x28 _x29 _x38 t
  have h7 : ¬ p true 2 4 := fun t => c5055 h h5 _x29 _x28 _x6 _x12 _x23 _x38 _x15 t _x31
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c1840 h _x30 h7 _x37 h6 _x27 h4 _x36 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c1841 h _x30 h7 _x37 h6 _x27 h4 _x36 t)
  exact c313 h _x26 _x23 _x28 _x29 h9 h8
theorem c5205 (_x11 : p false 1 6) (_x3 : p false 0 3) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c238 h _x6 _x3 _x12 t _x9 _x11
  have h1 : ¬ p false 0 4 := fun t => c240 h t _x3 _x12 _x15 _x11 _x9
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  exact c135 h _x26 h3 h2 _x28 _x29 _x38
theorem c5206 (_x25 : p true 0 4) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x6 : p false 0 6) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 _x28 _x29 _x38 t
  have h1 : ¬ p true 2 4 := fun t => c5055 h _x25 _x29 _x28 _x6 _x12 _x23 _x38 _x15 t _x31
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c670 h _x6 _x3 _x12 h3 h2 _x21
theorem c5207 (_x5 : ¬ p false 0 5) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c5191 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 0 1 := fun t => c170 h h0 t h2 h3 _x12 _x15
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c5198 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 0 3 := fun t => c5204 h t h8 _x36 _x15 _x31 h6 h0 _x37 h1 h7 _x12 _x29 _x23 _x38
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p true 0 4 := fun t => c5206 h t h10 _x15 _x31 h0 _x21 h7 _x12 _x29 _x23 _x38
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c680 h h12 h10 _x12 _x15 _x21 t
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p false 2 4 := fun t => c5125 h h0 h3 _x5 t h13 h10 h14 _x21 _x7 _x12 _x29 _x23 _x38
  have h16 : ¬ p true 2 4 := fun t => c45 h _x23 h5 _x29 _x38 h14 t
  exact c13 h h15 h16
theorem c5208 (_x5 : p false 0 5) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c716 h _x5 t _x16 _x12 _x15 _x21
  have h1 : ¬ p false 4 5 := fun t => c740 h _x6 _x5 t _x16 _x12 _x15
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c73 h h2 _x23 _x28 _x29 _x38 h3
theorem c5209 (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 _x28 _x29 _x38 t
  have h1 : ¬ p true 2 4 := fun t => c5055 h _x25 _x29 _x28 _x6 _x12 _x23 _x38 _x15 t _x31
  exact c1839 h _x30 h1 _x37 h0 _x27 _x32 _x39 _x42
theorem c5210 (_x15 : p false 2 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c5198 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c5191 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 0 1 := fun t => c170 h h1 t h4 h2 _x12 _x15
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p false 0 5 := fun t => c5208 h t _x15 h1 h2 _x21 h5 _x12 _x29 _x23 _x38
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c5207 h h8 t _x15 _x31 _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h11 : ¬ p true 3 6 := fun t => c271 h h9 h7 h5 h10 t _x38
  have h12 : ¬ p true 1 6 := fun t => c339 h h9 _x23 h10 t _x29 _x38
  have h13 : ¬ p true 5 6 := fun t => c281 h _x23 h7 _x29 _x38 t h10
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : ¬ p false 0 3 := fun t => c5205 h h14 t h9 _x15 h1 h4 h5 _x12 _x29 _x38
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c5209 h t h13 h12 h11 _x15 _x31 h0 h1 _x37 h3 h5 _x12 _x29 _x23 _x38
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c1849 h h17 h3 _x37 t h0 h12 h11 h13)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c1859 h h17 h3 t _x37 h0 h12 h11 h13)
  exact c97 h h16 _x23 h19 h18 _x31 _x29
theorem c5211 (_x34 : p true 2 4) (_x40 : p true 4 5) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c5210 h t _x31 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c5191 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p true 0 3 := fun t => c97 h t _x23 _x34 _x40 _x31 _x29
  have h7 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 _x40 _x34
  have h8 : ¬ p true 1 6 := fun t => c815 h t _x29 _x38 _x40 _x34 h1
  have h9 : ¬ p true 3 6 := fun t => c819 h _x31 _x29 t h1 _x34 _x40
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h14 : ¬ p false 1 5 := fun t => c562 h h2 h10 h3 h5 t _x21
  have h15 : ¬ p false 2 4 := fun t => c238 h h2 h10 _x12 t h5 h12
  have h16 : ¬ p false 3 5 := fun t => c576 h _x4 h10 t _x21 h12 h5
  have h17 : ¬ p false 0 2 := fun t => c4853 h _x34 _x4 h10 t h11
  have h18 : ¬ p false 0 5 := fun t => c516 h t h11 h5 h3 h13 _x21
  have h19 : ¬ p false 4 5 := fun t => c520 h h10 h11 h5 t _x21 h13
  exact c1526 h h17 _x7 h15 h0 h18 h14 h16 h19
theorem c5212 (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x31 : p true 1 5) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 3 6 := fun t => c166 h _x6 _x1 _x9 _x13 _x12 t
  have h2 : ¬ p false 1 3 := fun t => c154 h _x6 _x1 t _x12 _x13 _x20
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h4 : ¬ p true 0 5 := fun t => c343 h t _x23 h0 h3 _x29 _x31
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c624 h h5 t _x12 _x16 _x20 _x21
  have h7 : ¬ p false 0 3 := fun t => c672 h h5 t _x12 _x13 _x20 _x21
  exact c1424 h h6 _x7 _x14 _x15 h7 h2 _x17 h1
theorem c5213 (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c5191 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 2 5 := fun t => c714 h h0 h2 h1 _x12 t _x21
  have h4 : ¬ p false 2 6 := fun t => c5210 h t _x31 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c5198 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 4 6 := fun t => c785 h _x29 h9 h5 t _x40 _x38
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 2 4 := fun t => c5211 h t _x40 h2 _x31 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c706 h h0 h2 h13 _x12 t _x21
  have h15 : ¬ p false 0 1 := fun t => c5212 h t h14 h13 h11 h3 h4 _x31 h0 h1 h8 _x21 _x7 _x12 _x29 _x23
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c293 h _x23 h16 _x31 _x38 t h5
  have h18 : ¬ p true 5 6 := fun t => c281 h _x23 h16 _x29 _x38 t h5
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c1859 h _x25 h7 h12 _x37 h6 t h17 h18)
  have h21 : ¬ p false 0 5 := fun t => c708 h t h2 h13 _x12 h19 _x21
  have h22 : ¬ p true 0 5 := fun t => c339 h t _x23 h5 h20 _x29 _x38
  exact c5 h h21 h22
theorem c5214 (_x13 : p false 2 4) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c5191 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 4 5 := fun t => c5213 h t _x25 _x31 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c622 h h0 t _x12 h1 h3 _x21
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 2 5 := fun t => c714 h h0 h5 h1 _x12 t _x21
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c5210 h t _x31 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c5198 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h11 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c706 h h0 h5 _x13 _x12 t _x21
  have h14 : ¬ p false 0 3 := fun t => c670 h h0 t _x12 _x13 h3 _x21
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c345 h h15 _x23 h9 t _x31 _x29
  have h17 : ¬ p true 1 6 := fun t => c341 h h15 _x23 h9 t _x31 _x38
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c1849 h _x25 h11 _x37 h2 h10 h17 t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p true 0 5 := fun t => c343 h t _x23 h9 h18 _x29 _x31
  have h21 : ¬ p true 0 1 := fun t => c289 h h15 t _x31 h7 h9 h18
  have h22 : ¬ p false 1 3 := fun t => c256 h h0 h5 _x13 _x12 t h19
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h21)
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c1424 h h4 _x7 h6 h8 h14 h22 h13 t)
  exact c516 h h23 h24 h12 h1 h25 _x21
theorem c5215 (_x39 : p true 3 6) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 4 6 := fun t => c763 h _x31 h4 _x34 t _x39 _x38
  have h6 : ¬ p true 0 5 := fun t => c343 h t _x23 h1 _x39 _x29 _x31
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c1043 h _x22 t h6 _x27 _x30 _x37 _x40 h5)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : ¬ p true 1 6 := fun t => c341 h h7 _x23 h1 t _x31 _x38
  have h10 : ¬ p false 3 6 := fun t => c516 h h8 h0 h3 h2 t _x21
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c1424 h _x2 _x7 _x14 _x15 t _x8 _x17 h10)
  exact c564 h h8 h12 h2 h3 h11 _x21
theorem c5216 (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x15 : ¬ p false 2 6) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : ¬ p false 3 5 := fun t => c514 h _x6 h5 h3 h2 t _x21
  have h7 : ¬ p false 1 3 := fun t => c502 h _x6 h5 t h2 h0 _x21
  have h8 : ¬ p true 3 6 := fun t => c5215 h t h7 h6 _x22 _x34 _x2 _x40 _x14 _x15 _x31 _x27 _x37 _x30 _x21 _x7 _x29 _x23 _x38
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c516 h t h5 h3 h2 h9 _x21
  have h11 : ¬ p false 0 3 := fun t => c520 h t h5 h3 h0 _x21 h9
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : ¬ p true 1 6 := fun t => c339 h h12 _x23 h1 t _x29 _x38
  have h15 : ¬ p true 5 6 := fun t => c349 h h12 h13 _x29 h4 h1 t
  exact c1849 h _x25 _x30 _x37 _x40 _x27 h14 h8 h15
theorem c5217 (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c5210 h t _x31 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : ¬ p true 0 6 := fun t => c5198 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c5191 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 2 5 := fun t => c714 h h3 h7 h4 _x12 t _x21
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c5213 h t _x25 _x31 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c622 h h3 t _x12 h4 h11 _x21
  have h13 : ¬ p false 2 4 := fun t => c5214 h t _x25 _x31 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c5216 h t h14 h12 h10 h8 _x25 h0 _x31 h2 h3 _x37 h5 _x21 _x7 _x29 _x23 _x38)
  have h16 : ¬ p true 3 6 := fun t => c293 h _x23 h15 _x31 _x38 t h1
  have h17 : ¬ p true 5 6 := fun t => c281 h _x23 h15 _x29 _x38 t h1
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c1849 h _x25 h5 _x37 h10 h2 t h16 h17)
  have h20 : ¬ p true 0 3 := fun t => c301 h t h15 h19 h1 h9 _x38
  have h21 : ¬ p true 0 5 := fun t => c339 h t _x23 h1 h19 _x29 _x38
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h24 : ¬ p false 1 5 := fun t => c562 h h3 h22 h4 h6 t _x21
  have h25 : ¬ p false 0 1 := fun t => c520 h h22 t h6 h11 _x21 h18
  have h26 : ¬ p false 1 6 := fun t => c564 h h23 h22 h4 h6 t _x21
  have h27 : ¬ p false 1 3 := fun t => c550 h h3 h22 t h6 h11 _x21
  exact c1173 h h25 h27 h24 h26 h12 h13 h8 h0
theorem c5218 (_x22 : p true 0 1) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c293 h _x23 _x22 _x31 _x38 t _x36
  have h1 : ¬ p true 5 6 := fun t => c281 h _x23 _x22 _x29 _x38 t _x36
  have h2 : ¬ p true 2 5 := fun t => c43 h _x25 _x22 _x29 _x38 t _x34
  have h3 : ¬ p true 2 3 := fun t => c63 h _x25 _x22 _x31 _x38 t _x34
  exact c1693 h _x24 h3 _x37 h0 _x26 h2 _x40 h1
theorem c5219 (_x34 : p true 2 4) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 _x28 _x29 _x38 t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 0 3 := fun t => c127 h _x25 t _x38 _x31 _x28 _x34
  have h4 : ¬ p true 0 5 := fun t => c135 h t _x25 _x34 _x28 _x29 _x38
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h7 : ¬ p false 1 6 := fun t => c564 h h6 h5 h1 h2 t _x21
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c5218 h t h4 h3 _x34 h0 _x25 _x36 _x31 _x37 _x29 _x23 _x38
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c1043 h h9 h3 h4 _x27 _x30 _x37 h0 t)
  have h12 : ¬ p false 2 5 := fun t => c50 h h6 h10 h2 h1 _x12 t
  have h13 : ¬ p true 2 5 := fun t => c811 h h8 _x29 _x38 t _x34 h11
  exact c14 h h12 h13
theorem c5220 (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c5198 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c5191 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 2 6 := fun t => c5210 h t _x31 _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c5217 h t _x31 _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 4 5 := fun t => c73 h h8 _x23 h5 _x29 _x38 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p true 2 4 := fun t => c5219 h t h8 h7 _x31 h0 _x37 h3 _x21 h5 _x12 _x29 _x23 _x38
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c670 h h1 t _x12 h12 h10 _x21
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c345 h h14 _x23 h7 t _x31 _x29
  have h16 : ¬ p true 1 6 := fun t => c341 h h14 _x23 h7 t _x31 _x38
  have h17 : ¬ p true 4 6 := fun t => c229 h h8 h14 _x29 h5 h7 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c1839 h h3 h11 _x37 h9 h0 h16 t h15)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h21 : ¬ p false 2 5 := fun t => c834 h h18 h4 h2 _x12 t _x21
  have h22 : ¬ p false 3 5 := fun t => c826 h h18 h4 h12 _x12 t _x21
  have h23 : ¬ p true 0 1 := fun t => c293 h _x23 t _x31 _x38 h19 h7
  have h24 : ¬ p false 0 1 := fun t => c5212 h t h22 h12 h20 h21 h6 _x31 h1 h2 h4 _x21 _x7 _x12 _x29 _x23
  exact c1 h h24 h23
theorem c5221 (_x1 : p false 0 1) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c442 h _x6 t _x13 _x9 _x10 _x21
  have h1 : ¬ p false 0 3 := fun t => c562 h _x6 t _x16 _x9 _x10 _x21
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 5 := fun t => c394 h _x6 _x1 _x9 _x13 t _x21
  have h4 : ¬ p false 3 5 := fun t => c514 h _x6 _x1 _x9 _x16 t _x21
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c1424 h h0 _x7 h3 _x15 h1 t h4 _x18)
  have h6 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 h5 _x16 t _x21
  have h7 : ¬ p false 0 4 := fun t => c594 h _x6 t _x16 h5 _x10 _x21
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  exact c73 h h9 _x23 h2 _x29 _x38 h8
theorem c5222 (_x20 : p false 4 6) (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c730 h _x6 _x5 t _x12 _x16 _x20
  have h1 : ¬ p false 1 3 := fun t => c792 h _x10 t _x12 _x13 _x20 _x21
  have h2 : ¬ p false 3 5 := fun t => c734 h _x6 _x5 t _x12 _x13 _x20
  exact c1424 h _x2 _x7 h0 _x15 _x3 h1 h2 _x18
theorem c5223 (_x13 : p false 2 4) (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c5220 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p false 2 6 := fun t => c836 h h4 h2 h0 _x12 t _x21
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c5191 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h8 : ¬ p false 0 3 := fun t => c562 h h7 t h0 h2 h4 _x21
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 3 6 := fun t => c828 h h4 h2 _x13 _x12 t _x21
  have h12 : ¬ p false 0 2 := fun t => c442 h h7 t _x13 h2 h4 _x21
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : ¬ p false 0 1 := fun t => c5221 h t h11 _x13 h5 h4 h7 h0 h2 _x21 _x7 _x29 _x23 _x38
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c271 h t h15 h10 h6 h13 _x38
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c5222 h t h17 h12 h11 _x13 h5 h8 h4 h7 h0 _x21 _x7 _x12
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 0 4 := fun t => c229 h t h9 _x29 h10 h6 h19
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h22 : ¬ p false 2 5 := fun t => c714 h h7 h21 h0 _x12 t _x21
  have h23 : ¬ p false 3 5 := fun t => c706 h h7 h21 _x13 _x12 t _x21
  have h24 : ¬ p false 1 3 := fun t => c594 h h7 h21 h0 t h4 _x21
  exact c1424 h h12 _x7 h22 h5 h8 h24 h23 h11
theorem c5224 (_x8 : p false 1 3) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c594 h _x6 t _x16 _x8 _x10 _x21
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p true 4 5 := fun t => c73 h h1 _x23 _x28 _x29 _x38 t
  have h3 : ¬ p true 0 1 := fun t => c43 h h1 t _x29 _x38 _x35 _x34
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  exact c502 h _x6 h5 _x8 _x16 h4 _x21
theorem c5225 (_x18 : p false 3 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x10 : p false 1 5) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 h1 h0 _x18
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c339 h h3 _x23 _x36 t _x29 _x38
  have h5 : ¬ p true 4 5 := fun t => c107 h h3 _x24 _x29 _x28 _x34 t
  have h6 : ¬ p true 5 6 := fun t => c349 h h3 _x24 _x29 _x28 _x36 t
  have h7 : ¬ p true 0 4 := fun t => c135 h h3 t _x34 _x28 _x29 _x38
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c1849 h h7 _x30 _x37 h5 _x27 h4 t h6)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h10 : ¬ p true 0 1 := fun t => c271 h h3 t _x28 _x36 h8 _x38
  have h11 : ¬ p false 0 1 := fun t => c530 h _x6 t _x10 h9 h0 _x18
  exact c1 h h11 h10
theorem c5226 (_x14 : ¬ p false 2 5) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 0 3 := fun t => c562 h _x6 t _x16 _x9 _x10 _x21
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p false 1 3 := fun t => c5224 h t h5 h0 _x10 _x6 _x16 _x21 h4 _x29 _x23 _x38
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c1414 h _x7 _x13 _x14 _x15 h2 h6 t _x18)
  have h8 : ¬ p false 0 1 := fun t => c514 h _x6 t _x9 _x16 h7 _x21
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c43 h t h9 _x29 _x38 h5 h0
  have h11 : ¬ p true 1 6 := fun t => c301 h h3 h9 t h1 h5 _x38
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  exact c598 h _x6 h12 _x16 h7 _x10 h13
theorem c5227 (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c5191 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 0 6 := fun t => c5198 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : ¬ p true 1 5 := fun t => c5220 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c562 h h4 t h3 h1 h7 _x21
  have h9 : ¬ p false 2 6 := fun t => c836 h h7 h1 h3 _x12 t _x21
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : ¬ p false 2 4 := fun t => c5223 h t _x37 _x21 _x7 _x12 _x29 _x23 _x38
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p false 3 6 := fun t => c5225 h t h13 h11 h10 h7 h5 h4 _x37 h0 h2 _x29 _x23 _x38
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c5226 h t h14 h12 h9 h7 h4 h3 h1 _x21 _x7 _x29 _x23 _x38)
  have h16 : ¬ p false 0 4 := fun t => c714 h h4 t h3 _x12 h15 _x21
  have h17 : ¬ p false 1 6 := fun t => c834 h t h1 h3 _x12 h15 _x21
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  exact c233 h h18 h10 _x29 h19 h11 h13
theorem c5228 (_x14 : p false 2 5) (_x16 : p false 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c834 h t _x9 _x16 _x12 _x14 _x21
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 0 6 := fun t => c215 h t _x23 _x34 _x37 _x29 h1
  have h3 : ¬ p true 0 4 := fun t => c219 h t _x23 _x36 h1 _x29 _x37
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  exact c714 h h4 h5 _x16 _x12 _x14 _x21
theorem c5229 (_x32 : p true 1 6) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p false 2 5 := fun t => c5228 h t _x16 _x34 h3 h2 h1 _x21 _x12 _x29 _x23
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 1 5 := fun t => c857 h _x32 t _x38 h2 _x34 h3
  have h8 : ¬ p true 0 5 := fun t => c339 h t _x23 h3 _x32 _x29 _x38
  have h9 : ¬ p true 4 6 := fun t => c767 h _x32 h6 h5 _x38 h2 t
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h13 : ¬ p false 0 3 := fun t => c562 h _x6 t _x16 h1 h10 _x21
  have h14 : ¬ p false 0 2 := fun t => c624 h h11 t _x12 _x16 h12 _x21
  have h15 : ¬ p false 3 6 := fun t => c612 h _x6 h11 h10 h1 _x16 t
  have h16 : ¬ p false 2 4 := fun t => c5222 h h12 h11 h14 h15 t _x15 h13 h10 _x6 _x16 _x21 _x7 _x12
  exact c5226 h h4 h15 h16 _x15 h10 _x6 _x16 h1 _x21 _x7 _x29 _x23 _x38
theorem c5230 (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p false 1 5 := fun t => c5226 h _x14 _x18 _x13 _x15 t _x6 _x16 _x9 _x21 _x7 _x29 _x23 _x38
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c779 h h4 h1 h0 h2 _x37 t
  have h6 : ¬ p true 0 5 := fun t => c95 h t _x23 _x34 _x37 _x29 h4
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : ¬ p false 1 3 := fun t => c620 h _x6 h8 h7 _x16 t _x11
  have h10 : ¬ p false 3 5 := fun t => c616 h _x6 h8 t _x16 _x9 _x11
  exact c1414 h _x7 _x13 _x14 _x15 _x3 h9 h10 _x18
theorem c5231 (_x31 : p true 1 5) (_x18 : p false 3 6) (_x24 : p true 0 3) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c95 h t _x23 _x34 _x37 _x29 _x31
  have h1 : ¬ p true 0 1 := fun t => c65 h _x23 t _x31 _x38 _x37 _x34
  have h2 : ¬ p true 4 5 := fun t => c97 h _x24 _x23 _x34 t _x31 _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  exact c538 h h3 h4 _x11 _x18 _x16 h5
theorem c5232 (_x18 : p false 3 6) (_x24 : p true 0 3) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c5231 h t _x18 _x24 _x11 _x16 _x34 _x37 _x29 _x23 _x38
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p false 0 5 := fun t => c612 h _x6 t h1 _x9 _x16 _x18
  have h3 : ¬ p false 0 1 := fun t => c534 h _x4 t h1 _x21 _x18 _x16
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  exact c27 h h4 h5 _x28 _x34 _x37 _x38
theorem c5233 (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : ¬ p true 1 6 := fun t => c5229 h t _x6 _x16 _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c206 h _x6 t _x12 _x16 h1 h3
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p false 2 5 := fun t => c5228 h t _x16 _x34 h6 h5 h1 _x21 _x12 _x29 _x23
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p false 3 6 := fun t => c5232 h t h9 _x4 h3 _x6 _x16 _x34 h5 h1 _x21 h8 _x29 _x23 _x38
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c5230 h h10 t _x3 h3 _x6 h7 _x16 _x34 _x15 h5 h1 _x21 _x7 _x29 _x23 _x38)
  have h12 : ¬ p false 3 5 := fun t => c706 h _x6 _x4 h11 _x12 t _x21
  have h13 : ¬ p false 1 3 := fun t => c256 h _x6 _x4 h11 _x12 t h3
  exact c1424 h h4 _x7 h7 _x15 _x3 h13 h12 h10
theorem c5234 (_x3 : p false 0 3) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c562 h _x6 _x3 _x16 _x9 t _x21
  have h1 : ¬ p false 0 5 := fun t => c564 h t _x3 _x16 _x9 _x11 _x21
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  exact c95 h h3 _x23 _x34 _x37 _x29 h2
theorem c5235 (_x6 : p false 0 6) (_x16 : p false 3 4) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p false 2 5 := fun t => c5228 h t _x16 _x34 h3 h2 h1 _x21 _x12 _x29 _x23
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 1 6 := fun t => c5229 h t _x6 _x16 _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c5234 h t h8 _x6 _x16 _x34 h2 h1 _x21 _x29 _x23
  have h10 : ¬ p false 0 4 := fun t => c5233 h h9 t _x6 _x16 _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c79 h h11 _x23 h6 t _x38 h2
  have h13 : ¬ p true 4 5 := fun t => c73 h h11 _x23 h6 _x29 _x38 t
  have h14 : ¬ p true 0 1 := fun t => c31 h h11 t h6 h5 _x38 h2
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h18 : ¬ p false 1 3 := fun t => c5224 h t h5 _x34 h15 _x6 _x16 _x21 h6 _x29 _x23 _x38
  have h19 : ¬ p false 3 5 := fun t => c514 h _x6 h17 h1 _x16 t _x21
  have h20 : ¬ p false 3 6 := fun t => c530 h _x6 h17 h15 h16 _x16 t
  have h21 : ¬ p false 2 4 := fun t => c5221 h h17 h20 t _x15 h15 _x6 _x16 h1 _x21 _x7 _x29 _x23 _x38
  exact c1414 h _x7 h21 h4 _x15 h9 h18 h19 h20
theorem c5236 (_x16 : p false 3 4) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 0 6 := fun t => c5235 h t _x16 _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c215 h h6 _x23 _x34 h1 _x29 t
  have h8 : ¬ p true 4 6 := fun t => c191 h h6 _x23 h4 _x29 h1 t
  have h9 : ¬ p true 0 5 := fun t => c379 h h6 t _x38 _x29 h4 h0
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c5189 h h10 t _x15 h11 h6 _x16 h3 _x21 _x7 _x12 _x29 _x38)
  exact c564 h h12 h13 _x16 h3 h10 _x21
theorem c5237 (_x3 : p false 0 3) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 0 5 := fun t => c379 h _x27 t _x38 _x29 h0 h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 0 1 := fun t => c159 h _x27 t _x29 h4 _x34 h1
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c259 h _x27 t h4 _x29 h0 h1
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 h0 _x29 h4 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 h4 _x29 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 h0 _x29 _x38 t
  have h14 : ¬ p false 3 4 := fun t => c5236 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h15 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c4853 h _x34 h8 _x3 t h6
  have h18 : ¬ p false 2 5 := fun t => c676 h h8 _x3 _x12 t _x21 h10
  have h19 : ¬ p false 2 4 := fun t => c186 h _x3 h6 h12 h10 t _x12
  have h20 : ¬ p false 3 5 := fun t => c576 h h8 _x3 t _x21 h12 h16
  have h21 : ¬ p false 1 3 := fun t => c552 h h3 _x3 t h16 h10 _x21
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c1427 h h17 _x7 h19 _x15 h21 h14 h20 t)
  have h24 : ¬ p false 4 5 := fun t => c520 h _x3 h6 h16 t _x21 h23
  have h25 : ¬ p false 1 5 := fun t => c582 h h3 _x3 h23 h10 h16 t
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h27 : p true 1 5 := Classical.byContradiction (fun t => c10 h h25 t)
  have h28 : ¬ p true 3 6 := fun t => c639 h _x27 _x23 _x34 h26 _x38 t
  exact c3320 h h2 h7 h5 h28 h9 h26 h27 h4 h13 _x29 h11 h22 h0
theorem c5238 (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c208 h _x4 t _x12 _x18 _x11 _x9
  have h1 : ¬ p false 3 5 := fun t => c522 h _x5 _x1 _x9 _x20 _x18 t
  have h2 : ¬ p false 1 3 := fun t => c512 h _x4 _x1 t _x18 _x21 _x19
  exact c1421 h h0 _x13 _x14 _x15 _x3 h2 _x16 h1
theorem c5239 (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c5238 h t _x13 _x14 _x19 _x3 _x5 _x1 _x4 _x20 _x11 _x16 _x15 _x9 _x21 _x12
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1413 h _x7 _x13 _x14 _x15 _x3 _x16 t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c1415 h _x7 _x13 _x14 _x15 _x3 t _x16 h0)
  exact c508 h _x4 _x1 h2 h1 _x21 _x20
theorem c5240 (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c5239 h t _x14 _x19 _x3 _x5 _x1 _x4 _x20 _x11 _x16 _x15 _x9 _x21 _x7 _x12)
  have h1 : ¬ p false 3 6 := fun t => c828 h _x10 _x9 h0 _x12 t _x21
  have h2 : ¬ p false 3 5 := fun t => c826 h _x11 _x9 h0 _x12 t _x21
  have h3 : ¬ p false 0 2 := fun t => c448 h _x5 t h0 _x20 _x11 _x10
  have h4 : ¬ p false 1 3 := fun t => c792 h _x10 t _x12 h0 _x20 _x21
  exact c1422 h h3 _x7 _x14 _x15 h4 _x16 h2 h1
theorem c5241 (_x19 : p false 4 5) (_x10 : p false 1 5) (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c5240 h t _x19 _x10 _x3 _x5 _x1 _x4 _x20 _x11 _x16 _x15 _x9 _x21 _x7 _x12)
  have h1 : ¬ p false 2 4 := fun t => c426 h _x4 _x1 _x11 _x21 h0 t
  have h2 : ¬ p false 3 6 := fun t => c842 h _x11 _x9 _x19 h0 _x12 t
  have h3 : ¬ p false 0 2 := fun t => c456 h _x4 t h0 _x21 _x11 _x9
  have h4 : ¬ p false 1 3 := fun t => c794 h _x11 t _x12 h0 _x19 _x20
  exact c1430 h h3 _x7 h1 _x15 _x3 h4 _x16 h2
theorem c5242 (_x27 : p true 0 6) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c5236 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 h2 _x29 t
  have h7 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 h5 _x29 h2 t
  have h8 : ¬ p true 0 4 := fun t => c259 h _x27 t h2 _x29 h5 h1
  have h9 : ¬ p true 0 1 := fun t => c159 h _x27 t _x29 h2 _x34 h1
  have h10 : ¬ p true 0 5 := fun t => c379 h _x27 t _x38 _x29 h5 h1
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h16 : ¬ p false 0 3 := fun t => c5237 h t _x27 _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c363 h _x27 h17 _x38 t h5 h1
  have h19 : ¬ p true 4 5 := fun t => c695 h _x27 h17 _x38 t _x34 h1
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  exact c5241 h h21 h20 _x12 h16 h15 h14 h13 h12 h11 h0 _x15 h4 _x21 _x7
theorem c5243 (_x14 : p false 2 5) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c426 h _x4 _x1 _x11 _x21 _x14 t
  have h1 : ¬ p false 3 6 := fun t => c842 h _x11 _x9 _x19 _x14 _x12 t
  have h2 : ¬ p false 0 2 := fun t => c456 h _x4 t _x14 _x21 _x11 _x9
  have h3 : ¬ p false 1 3 := fun t => c376 h _x6 _x5 _x14 _x12 t _x11
  exact c1430 h h2 _x7 h0 _x15 _x3 h3 _x16 h1
theorem c5244 (_x19 : p false 4 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c5243 h t _x19 _x1 _x4 _x5 _x11 _x3 _x6 _x16 _x15 _x9 _x21 _x7 _x12
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c5155 h t h0 _x1 _x4 _x15 _x16 _x20 _x11 _x6 _x19 _x3 _x5 _x21 _x7 _x12)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c5239 h t h0 _x19 _x3 _x5 _x1 _x4 _x20 _x11 _x16 _x15 _x9 _x21 _x7 _x12)
  exact c154 h _x6 _x1 h1 _x12 h2 _x20
theorem c5245 (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c828 h _x10 _x9 _x13 _x12 t _x21
  have h1 : ¬ p false 0 2 := fun t => c442 h _x6 t _x13 _x9 _x10 _x21
  have h2 : ¬ p false 3 5 := fun t => c706 h _x6 _x4 _x13 _x12 t _x21
  have h3 : ¬ p false 1 3 := fun t => c256 h _x6 _x4 _x13 _x12 t _x11
  exact c1422 h h1 _x7 _x14 _x15 h3 _x16 h2 h0
theorem c5246 (_x8 : ¬ p false 1 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1416 h _x7 _x13 _x14 _x15 _x3 _x8 _x16 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1415 h _x7 _x13 _x14 _x15 _x3 _x8 _x16 t)
  exact c590 h _x6 _x4 _x9 _x10 h0 h1
theorem c5247 (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c5245 h t _x14 _x10 _x4 _x11 _x6 _x16 _x15 _x9 _x21 _x7 _x12
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c5246 h t h0 _x14 _x10 _x4 _x3 _x6 _x16 _x15 _x9 _x7)
  have h2 : ¬ p false 3 6 := fun t => c608 h _x5 _x4 _x20 t h1 _x10
  have h3 : ¬ p false 3 5 := fun t => c508 h _x4 _x1 h1 t _x21 _x20
  exact c1413 h _x7 h0 _x14 _x15 _x3 _x16 h3 h2
theorem c5248 (_x10 : p false 1 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c5247 h t _x10 _x1 _x4 _x20 _x5 _x11 _x3 _x6 _x16 _x15 _x9 _x21 _x7 _x12)
  have h1 : ¬ p false 2 4 := fun t => c426 h _x4 _x1 _x11 _x21 h0 t
  have h2 : ¬ p false 0 2 := fun t => c456 h _x4 t h0 _x21 _x11 _x9
  have h3 : ¬ p false 3 6 := fun t => c302 h _x5 _x1 _x11 t _x12 h0
  have h4 : ¬ p false 1 3 := fun t => c376 h _x6 _x5 h0 _x12 t _x11
  exact c1430 h h2 _x7 h1 _x15 _x3 h4 _x16 h3
theorem c5249 (_x1 : p false 0 1) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 4 5 := fun t => c5244 h t _x1 _x4 _x20 _x5 _x11 _x3 _x6 _x16 _x15 _x9 _x21 _x7 _x12
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : ¬ p true 1 5 := fun t => c97 h h0 _x23 _x34 h2 t _x29
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  exact c5248 h h4 _x1 _x12 _x4 _x20 _x5 _x11 _x3 _x6 _x16 _x15 _x9 _x21 _x7
theorem c5250 (_x4 : p false 0 4) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c5242 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p false 3 4 := fun t => c5236 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 0 1 := fun t => c5249 h t _x4 _x20 _x5 _x11 _x3 h1 h2 _x34 _x15 h5 _x21 _x7 _x12 _x29 _x23
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c65 h _x23 h7 t _x38 h3 _x34
  have h9 : ¬ p true 4 5 := fun t => c45 h _x23 h7 _x29 _x38 t _x34
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : ¬ p false 2 5 := fun t => c5153 h t _x4 _x15 h2 _x20 _x11 h1 h11 _x3 _x5 h10 _x7 _x12
  have h13 : ¬ p false 2 4 := fun t => c5245 h t h12 h10 _x4 _x11 h1 h2 _x15 h5 _x21 _x7 _x12
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c5246 h t h13 h12 h10 _x4 _x3 h1 h2 _x15 h5 _x7)
  have h15 : ¬ p false 3 6 := fun t => c608 h _x5 _x4 _x20 t h14 h10
  have h16 : ¬ p false 3 5 := fun t => c604 h h1 _x4 h11 t h14 _x11
  exact c1413 h _x7 h13 h12 _x15 _x3 h2 h16 h15
theorem c5251 (_x22 : p true 0 1) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c135 h t _x25 _x34 _x28 _x29 _x38
  have h1 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 _x28 t _x38 _x37
  have h2 : ¬ p true 3 6 := fun t => c163 h _x25 _x22 _x29 t _x36 _x34
  exact c1904 h h0 _x31 h1 _x40 _x27 _x32 h2 _x41
theorem c5252 (_x14 : p false 2 5) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c422 h _x5 _x1 _x11 _x20 t _x14
  have h1 : ¬ p false 3 6 := fun t => c842 h _x11 _x9 _x19 _x14 _x12 t
  have h2 : ¬ p false 0 2 := fun t => c454 h _x6 t _x14 _x19 _x9 _x11
  have h3 : ¬ p false 1 3 := fun t => c376 h _x6 _x5 _x14 _x12 t _x11
  exact c1430 h h2 _x7 h0 _x15 _x3 h3 _x16 h1
theorem c5253 (_x8 : ¬ p false 1 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1416 h _x7 _x13 _x14 _x15 _x3 _x8 _x16 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1415 h _x7 _x13 _x14 _x15 _x3 _x8 _x16 t)
  exact c518 h _x6 _x1 _x9 _x19 h0 h1
theorem c5254 (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c5253 h t _x13 _x14 _x1 _x19 _x3 _x6 _x16 _x15 _x9 _x7)
  have h1 : ¬ p false 3 6 := fun t => c618 h _x6 _x5 _x19 _x9 h0 t
  have h2 : ¬ p false 3 5 := fun t => c506 h _x6 _x1 h0 t _x19 _x20
  exact c1413 h _x7 _x13 _x14 _x15 _x3 _x16 h2 h1
theorem c5255 (_x20 : p false 4 6) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 0 6 := fun t => c5242 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c5236 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 4 := fun t => c5250 h t _x20 _x5 _x11 _x3 _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c79 h h10 _x23 h8 t _x38 h5
  have h12 : ¬ p true 4 5 := fun t => c73 h h10 _x23 h8 _x29 _x38 t
  have h13 : ¬ p true 1 6 := fun t => c219 h h10 _x23 h4 t _x29 h5
  have h14 : ¬ p true 4 6 := fun t => c229 h h10 h0 _x29 h8 h4 t
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h17 : ¬ p true 0 1 := fun t => c5251 h t h14 h13 h12 h11 h10 h1 _x34 h4 h5 h8 _x29 _x38
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h19 : ¬ p false 2 5 := fun t => c5252 h t h18 h16 _x20 _x5 _x11 _x3 h2 h3 _x15 h7 _x7 _x12
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c5254 h t h19 h18 h16 _x20 _x5 _x3 h2 h3 _x15 h7 _x7)
  have h21 : ¬ p false 3 6 := fun t => c828 h h15 h7 h20 _x12 t _x21
  have h22 : ¬ p false 0 2 := fun t => c442 h h2 t h20 h7 h15 _x21
  have h23 : ¬ p false 3 5 := fun t => c734 h h2 _x5 t _x12 h20 _x20
  have h24 : ¬ p false 1 3 := fun t => c792 h h15 t _x12 h20 _x20 _x21
  exact c1422 h h22 _x7 h19 _x15 h24 h3 h23 h21
theorem c5256 (_x5 : p false 0 5) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 0 6 := fun t => c5242 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c5236 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 4 6 := fun t => c5255 h t _x5 _x11 _x3 _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 0 1 := fun t => c161 h _x23 t _x29 h5 h10 h4
  have h12 : ¬ p true 0 4 := fun t => c229 h t h0 _x29 h8 h4 h10
  have h13 : ¬ p true 4 5 := fun t => c665 h h0 _x23 h4 h10 t _x38
  have h14 : ¬ p true 1 5 := fun t => c783 h t h8 h4 h10 h5 _x38
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h19 : ¬ p false 2 5 := fun t => c5243 h t h17 h15 h16 _x5 _x11 _x3 h2 h3 _x15 h7 _x21 _x7 _x12
  have h20 : ¬ p false 2 4 := fun t => c5245 h t h19 h18 h16 _x11 h2 h3 _x15 h7 _x21 _x7 _x12
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c5246 h t h20 h19 h18 h16 _x3 h2 h3 _x15 h7 _x7)
  have h22 : ¬ p false 3 6 := fun t => c512 h h16 h15 h21 t _x21 h17
  have h23 : ¬ p false 3 5 := fun t => c604 h h2 h16 h17 t h21 _x11
  exact c1413 h _x7 h20 h19 _x15 _x3 h3 h23 h22
theorem c5257 (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c5245 h t _x14 _x10 _x4 _x11 _x6 _x16 _x15 _x9 _x21 _x7 _x12
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c5246 h t h0 _x14 _x10 _x4 _x3 _x6 _x16 _x15 _x9 _x7)
  have h2 : ¬ p false 3 6 := fun t => c512 h _x4 _x1 h1 t _x21 _x19
  have h3 : ¬ p false 3 5 := fun t => c604 h _x6 _x4 _x19 t h1 _x11
  exact c1413 h _x7 h0 _x14 _x15 _x3 _x16 h3 h2
theorem c5258 (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 0 6 := fun t => c5242 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c5236 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 5 := fun t => c5256 h t _x11 _x3 _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c125 h h10 h0 h5 _x34 h8 t
  have h12 : ¬ p true 4 5 := fun t => c71 h h10 _x23 h8 _x29 h5 t
  have h13 : ¬ p true 0 1 := fun t => c27 h h10 t h8 _x34 h5 _x38
  have h14 : ¬ p true 4 6 := fun t => c663 h h10 _x23 h4 t h5 _x38
  have h15 : ¬ p true 0 4 := fun t => c135 h h10 t _x34 h8 _x29 _x38
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c5257 h t h20 h18 h17 h16 _x11 _x3 h2 h3 _x15 h7 _x21 _x7 _x12)
  have h22 : ¬ p false 2 4 := fun t => c426 h h20 h18 _x11 _x21 h21 t
  have h23 : ¬ p false 3 6 := fun t => c842 h _x11 h7 h17 h21 _x12 t
  have h24 : ¬ p false 0 2 := fun t => c456 h h20 t h21 _x21 _x11 h7
  have h25 : ¬ p false 1 3 := fun t => c794 h _x11 t _x12 h21 h17 h19
  exact c1430 h h24 _x7 h22 _x15 _x3 h25 h3 h23
theorem c5259 (_x14 : p false 2 5) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c406 h _x6 _x1 _x10 _x14 t _x20
  have h1 : ¬ p false 1 3 := fun t => c796 h _x9 t _x12 _x14 _x21 _x20
  have h2 : ¬ p false 0 2 := fun t => c450 h _x6 t _x14 _x10 _x9 _x20
  have h3 : ¬ p false 3 6 := fun t => c728 h _x5 _x4 _x20 t _x12 _x14
  exact c1430 h h2 _x7 h0 _x15 _x3 h1 _x16 h3
theorem c5260 (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c5242 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p false 3 4 := fun t => c5236 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p false 1 6 := fun t => c5258 h t _x3 _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c857 h h10 t _x38 h4 _x34 h3
  have h12 : ¬ p true 0 4 := fun t => c219 h t _x23 h3 h10 _x29 h4
  have h13 : ¬ p true 0 5 := fun t => c339 h t _x23 h3 h10 _x29 _x38
  have h14 : ¬ p true 4 5 := fun t => c815 h h10 _x29 _x38 t _x34 h3
  have h15 : ¬ p true 4 6 := fun t => c201 h h8 _x23 h7 h10 t h4
  have h16 : ¬ p true 0 1 := fun t => c181 h h8 t h10 h3 _x34 h4
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h23 : ¬ p false 2 5 := fun t => c5259 h t h22 h21 h19 h18 h17 _x3 h1 h2 _x15 h6 _x21 _x7 _x12
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c5254 h t h23 h22 h20 h21 h19 _x3 h1 h2 _x15 h6 _x7)
  have h25 : ¬ p false 3 6 := fun t => c828 h h17 h6 h24 _x12 t _x21
  have h26 : ¬ p false 0 2 := fun t => c442 h h1 t h24 h6 h17 _x21
  have h27 : ¬ p false 3 5 := fun t => c706 h h1 h18 h24 _x12 t _x21
  have h28 : ¬ p false 1 3 := fun t => c792 h h17 t _x12 h24 h21 _x21
  exact c1422 h h26 _x7 h23 _x15 h28 h2 h27 h25
theorem c5261 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c670 h _x6 _x3 _x12 _x13 t _x21
  have h1 : ¬ p false 1 6 := fun t => c238 h _x6 _x3 _x12 _x13 _x9 t
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c815 h h3 _x29 _x38 h2 _x34 _x36
theorem c5262 (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x22 : ¬ p true 0 1) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 _x40
  have h3 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 h1 t _x40 _x38
  have h4 : ¬ p true 0 5 := fun t => c71 h t _x23 _x28 _x29 _x37 _x40
  have h5 : ¬ p true 1 6 := fun t => c815 h t _x29 _x38 _x40 _x34 h1
  have h6 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h1 t _x40 _x37
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h10 : ¬ p false 0 2 := fun t => c4484 h h6 _x34 _x37 h7 _x3 t _x1
  have h11 : ¬ p false 3 5 := fun t => c524 h _x3 _x1 _x9 h8 _x21 t
  have h12 : ¬ p false 1 3 := fun t => c552 h h9 _x3 t _x9 h8 _x21
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c1417 h h10 _x13 _x14 _x15 h12 _x16 h11 t)
  have h14 : ¬ p false 1 5 := fun t => c582 h h9 _x3 h13 h8 _x9 t
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c97 h t _x23 _x34 _x40 h15 _x29
  have h17 : ¬ p true 3 6 := fun t => c819 h h15 _x29 t h1 _x34 _x40
  exact c3149 h h4 h16 _x22 h5 _x37 h15 h6 h17 h3 h0 _x29
theorem c5263 (_x14 : ¬ p false 2 5) (_x22 : ¬ p true 0 1) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 4 5 := fun t => c5262 h t _x14 _x22 _x1 _x13 _x3 _x16 _x34 _x15 _x37 _x9 _x21 h0 _x29 _x23 _x38
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c550 h _x6 _x3 t _x9 h3 _x21
  have h5 : ¬ p false 3 6 := fun t => c520 h _x3 _x1 _x9 h3 _x21 t
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c1412 h _x7 _x13 _x14 _x15 h4 _x16 t h5)
  have h7 : ¬ p false 4 6 := fun t => c524 h _x3 _x1 _x9 t _x21 h6
  have h8 : ¬ p false 1 6 := fun t => c574 h _x6 _x3 h6 h3 _x9 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  exact c767 h h10 h0 h1 _x38 _x37 h9
theorem c5264 (_x14 : p false 2 5) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c306 h _x3 _x1 t _x21 _x14 _x12
  have h1 : ¬ p false 4 5 := fun t => c54 h _x3 _x1 _x9 t _x14 _x12
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c815 h h2 _x29 _x38 h3 _x34 _x36
theorem c5265 (_x1 : p false 0 1) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 0 6 := fun t => c5242 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c5260 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38)
  have h6 : ¬ p false 2 4 := fun t => c5261 h t h5 h4 _x34 h2 h1 _x21 _x12 _x29 _x38
  have h7 : ¬ p false 3 4 := fun t => c5236 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 2 5 := fun t => c5264 h t _x1 h5 _x34 h2 h1 _x21 _x12 _x29 _x38
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c5263 h h10 t _x1 h6 h5 h4 h7 _x34 _x15 h8 h1 _x21 _x7 _x29 _x23 _x38)
  have h13 : ¬ p true 1 5 := fun t => c65 h _x23 h12 t _x38 h8 _x34
  have h14 : ¬ p true 4 6 := fun t => c161 h _x23 h12 _x29 h8 t h2
  have h15 : ¬ p true 0 4 := fun t => c31 h t h12 h9 h11 _x38 h8
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h19 : ¬ p false 3 6 := fun t => c584 h h18 h5 t _x21 h16 h1
  have h20 : ¬ p false 1 3 := fun t => c556 h h18 h5 t h16 _x21 h17
  have h21 : ¬ p false 3 5 := fun t => c524 h h5 _x1 h1 h17 _x21 t
  exact c1412 h _x7 h6 h10 _x15 h20 h7 h21 h19
theorem c5266 (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 3 4 := fun t => c5236 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : ¬ p true 0 6 := fun t => c5242 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c5260 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38)
  have h9 : ¬ p false 2 4 := fun t => c5261 h t h8 h7 _x34 h0 h3 _x21 _x12 _x29 _x38
  have h10 : ¬ p false 0 1 := fun t => c5265 h t _x34 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c65 h _x23 h11 t _x38 h1 _x34
  have h13 : ¬ p true 0 5 := fun t => c27 h t h11 h4 _x34 h1 _x38
  have h14 : ¬ p true 4 6 := fun t => c161 h _x23 h11 _x29 h1 t h0
  have h15 : ¬ p true 4 5 := fun t => c45 h _x23 h11 _x29 _x38 t _x34
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h20 : ¬ p false 3 6 := fun t => c582 h h17 h8 t h18 h3 h16
  have h21 : ¬ p false 1 3 := fun t => c552 h h17 h8 t h3 h18 _x21
  have h22 : ¬ p false 3 5 := fun t => c570 h h7 h8 t h16 h3 h18
  have h23 : ¬ p false 2 5 := fun t => c674 h h7 h8 _x12 t h19 h18
  exact c1412 h _x7 h9 h23 _x15 h21 h5 h22 h20
theorem c5267 (_x3 : p false 0 3) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c670 h _x6 _x3 _x12 _x13 t _x21
  have h1 : ¬ p false 1 6 := fun t => c238 h _x6 _x3 _x12 _x13 _x9 t
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h4 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 h2
  have h5 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 _x36 t h2 _x38
  have h6 : ¬ p true 2 5 := fun t => c807 h h3 _x29 _x37 h2 t _x36
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  exact c676 h h7 _x3 _x12 h9 _x21 h8
theorem c5268 (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 _x40
  have h1 : ¬ p true 0 5 := fun t => c71 h t _x23 _x28 _x29 _x37 _x40
  have h2 : ¬ p true 1 5 := fun t => c81 h _x24 _x23 _x28 t _x40 _x37
  have h3 : ¬ p true 2 5 := fun t => c33 h _x24 _x22 _x28 t _x40 _x37
  exact c1805 h h0 _x30 _x34 _x41 h1 h2 h3 _x42
theorem c5269 (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x19 : p false 4 5) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p false 3 6 := fun t => c722 h _x6 h0 _x19 _x14 _x12 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p true 1 5 := fun t => c293 h _x23 _x22 t _x38 h2 _x36
  have h4 : ¬ p true 0 5 := fun t => c271 h t _x22 _x28 _x36 h2 _x38
  exact c1805 h _x25 _x30 _x34 _x41 h4 h3 _x35 _x42
theorem c5270 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c79 h _x25 _x23 _x28 t _x38 _x37
  have h1 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 _x28 _x36 t _x37
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c828 h h2 _x9 _x13 _x12 h3 _x21
theorem c5271 (_x14 : p false 2 5) (_x6 : p false 0 6) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 0 3 := fun t => c5267 h t _x6 h1 _x36 _x37 h0 _x21 _x28 _x12 _x29 _x23 _x38
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p false 0 1 := fun t => c394 h _x6 t h0 h1 _x14 _x21
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c161 h _x23 h5 _x29 _x37 t _x36
  have h7 : ¬ p true 5 6 := fun t => c281 h _x23 h5 _x29 _x38 t _x36
  have h8 : ¬ p true 4 5 := fun t => c5268 h t h7 h6 h5 h3 _x34 _x37 _x30 _x28 _x29 _x23 _x38
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p true 0 4 := fun t => c5270 h t h5 h1 _x36 _x37 h0 _x21 _x28 _x12 _x23 _x38
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c5269 h h10 t h9 h7 h6 h5 _x14 _x6 _x34 _x36 _x30 _x28 _x12 _x23 _x38)
  have h13 : ¬ p false 3 6 := fun t => c722 h _x6 h11 h9 _x14 _x12 t
  have h14 : ¬ p true 1 6 := fun t => c301 h h3 h5 t _x36 h12 _x38
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p true 1 5 := fun t => c293 h _x23 h5 t _x38 h15 _x36
  have h18 : ¬ p false 1 5 := fun t => c478 h _x6 h11 h1 _x14 t h16
  exact c10 h h18 h17
theorem c5272 (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c5266 h t _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 3 5 := fun t => c706 h _x6 h2 h1 _x12 t _x21
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : ¬ p false 2 5 := fun t => c5271 h t _x6 h0 h7 h6 h5 _x21 h4 _x12 _x29 _x23 _x38
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h11 : ¬ p false 0 3 := fun t => c5267 h t _x6 h1 h7 h6 h10 _x21 h4 _x12 _x29 _x23 _x38
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c281 h _x23 _x22 _x29 _x38 t h7
  have h14 : ¬ p true 4 5 := fun t => c33 h h12 _x22 h4 h9 t h6
  have h15 : ¬ p true 1 6 := fun t => c301 h h12 _x22 t h7 h9 _x38
  have h16 : ¬ p true 0 6 := fun t => c279 h t _x22 _x29 _x38 h9 h7
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c1854 h _x25 h5 h0 h14 h16 h15 t h13)
  have h20 : ¬ p false 1 3 := fun t => c790 h h18 t _x12 h1 h17 _x21
  have h21 : ¬ p true 1 5 := fun t => c293 h _x23 _x22 t _x38 h19 h7
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h23 : ¬ p false 3 6 := fun t => c828 h h22 h10 h1 _x12 t _x21
  have h24 : ¬ p false 0 2 := fun t => c442 h _x6 t h1 h10 h22 _x21
  exact c1424 h h24 _x7 h8 _x15 h11 h20 h3 h23
theorem c5273 (_x25 : ¬ p true 0 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 2 4 := fun t => c5266 h t _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h5 : ¬ p false 2 5 := fun t => c5271 h t _x6 h4 h3 h2 h1 _x21 h0 _x12 _x29 _x23 _x38
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h9 : ¬ p false 0 3 := fun t => c5267 h t _x6 h8 h3 h2 h7 _x21 h0 _x12 _x29 _x23 _x38
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p false 3 5 := fun t => c706 h _x6 h11 h8 _x12 t _x21
  have h13 : ¬ p true 0 1 := fun t => c5272 h t _x25 _x6 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c166 h _x6 h14 h7 h8 _x12 t
  have h16 : ¬ p false 1 3 := fun t => c154 h _x6 h14 t _x12 h8 _x20
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c1424 h t _x7 h5 _x15 h9 h16 h12 h15)
  have h19 : ¬ p false 1 5 := fun t => c416 h h18 h14 t _x21 _x20 h8
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c333 h h10 _x23 h6 h20 t h17
  have h22 : ¬ p true 4 5 := fun t => c81 h h10 _x23 h0 h20 t h2
  have h23 : ¬ p true 0 5 := fun t => c343 h t _x23 h3 h17 _x29 h20
  have h24 : ¬ p false 3 4 := fun t => c5212 h h14 h12 h8 _x20 h5 _x15 h20 _x6 t h7 _x21 _x7 _x12 _x29 _x23
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  exact c5155 h h16 h5 h14 h11 _x15 h24 _x20 h25 _x6 h26 h9 h27 _x21 _x7 _x12
theorem c5274 (_x20 : p false 4 6) (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 2 4 := fun t => c5266 h t _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h5 : ¬ p false 2 5 := fun t => c5271 h t _x6 h4 h3 h2 h1 _x21 h0 _x12 _x29 _x23 _x38
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h8 : ¬ p false 0 3 := fun t => c5267 h t _x6 h7 h3 h2 h6 _x21 h0 _x12 _x29 _x23 _x38
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c5273 h t _x20 _x6 _x15 _x21 _x7 _x12 _x29 _x23 _x38)
  have h10 : ¬ p true 1 5 := fun t => c79 h h9 _x23 h0 t _x38 h2
  have h11 : ¬ p true 1 6 := fun t => c219 h h9 _x23 h3 t _x29 h2
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : ¬ p false 3 6 := fun t => c828 h h12 h6 h7 _x12 t _x21
  have h15 : ¬ p false 0 2 := fun t => c442 h _x6 t h7 h6 h12 _x21
  have h16 : ¬ p false 1 3 := fun t => c792 h h12 t _x12 h7 _x20 _x21
  have h17 : ¬ p false 3 5 := fun t => c826 h h13 h6 h7 _x12 t _x21
  exact c1424 h h15 _x7 h5 _x15 h8 h16 h17 h14
theorem c5275 (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c5266 h t _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 0 3 := fun t => c5267 h t _x6 h1 h2 h3 h5 _x21 h6 _x12 _x29 _x23 _x38
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 2 5 := fun t => c5271 h t _x6 h0 h2 h3 h4 _x21 h6 _x12 _x29 _x23 _x38
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p false 4 6 := fun t => c5274 h t _x6 _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c161 h _x23 t _x29 h3 h12 h2
  have h14 : ¬ p true 1 6 := fun t => c767 h t h6 h10 _x38 h3 h12
  have h15 : ¬ p true 1 5 := fun t => c783 h t h6 h2 h12 h3 _x38
  have h16 : ¬ p true 0 4 := fun t => c229 h t h8 _x29 h6 h2 h12
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h21 : ¬ p false 3 6 := fun t => c166 h _x6 h17 h5 h1 _x12 t
  have h22 : ¬ p false 3 4 := fun t => c5221 h h17 h21 h1 _x15 h19 _x6 t h5 _x21 _x7 _x29 _x23 _x38
  exact c5245 h h1 h9 h19 h20 h18 _x6 h22 _x15 h5 _x21 _x7 _x12
theorem c5276 (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 2 4 := fun t => c5266 h t _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c5275 h t _x15 _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c311 h h8 _x23 h3 _x29 _x38 t
  have h10 : ¬ p true 4 6 := fun t => c191 h h8 _x23 h3 _x29 h0 t
  have h11 : ¬ p true 0 4 := fun t => c259 h h8 t h0 _x29 h3 h4
  have h12 : ¬ p true 0 5 := fun t => c379 h h8 t _x38 _x29 h3 h4
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h16 : ¬ p false 0 3 := fun t => c672 h h15 t _x12 h6 h13 _x21
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c363 h h8 h17 _x38 t h3 h4
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c1805 h h11 h1 h5 h10 h12 h18 t h9)
  have h21 : ¬ p true 0 1 := fun t => c279 h h8 t _x29 _x38 h20 h4
  have h22 : ¬ p true 1 6 := fun t => c335 h h8 _x23 h20 _x38 _x29 t
  have h23 : ¬ p true 4 5 := fun t => c687 h h8 h17 h0 t h20 h4
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h21)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h27 : p false 3 4 := Classical.byContradiction (fun t => c5241 h h26 h19 _x12 h16 h15 h24 h14 h13 h25 t _x15 h2 _x21 _x7)
  exact c5189 h h25 h16 _x15 h13 h8 h27 h2 _x21 _x7 _x12 _x29 _x38
theorem c5277 (_x22 : p true 0 1) (_x26 : ¬ p true 0 5) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 _x37 t _x36
  have h1 : ¬ p true 2 5 := fun t => c279 h _x27 _x22 _x29 _x38 t _x36
  exact c1805 h _x25 _x30 h0 _x41 _x26 _x31 h1 _x42
theorem c5278 (_x27 : p true 0 6) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 0 2 := fun t => c464 h h2 t h3 _x21 h4 h1
  have h6 : ¬ p false 3 4 := fun t => c836 h h4 h1 t _x12 h3 _x21
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 h8 _x29 _x38 t
  have h10 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 h8 _x29 h7 t
  have h11 : ¬ p true 0 5 := fun t => c379 h _x27 t _x38 _x29 h8 _x36
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : ¬ p true 0 1 := fun t => c5277 h t h11 h10 h9 _x27 _x31 _x25 _x36 h7 h0 _x29 _x38
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c414 h h2 h15 h4 _x21 h3 t
  have h17 : ¬ p false 1 3 := fun t => c276 h h13 h15 t _x12 h3 _x21
  exact c5060 h h12 h15 _x7 h6 h13 h17 h1 h2 _x12 h5 h3 h16
theorem c5279 (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c294 h t _x1 _x10 _x21 _x15 _x12
  have h1 : ¬ p false 2 4 := fun t => c414 h _x4 _x1 _x10 _x21 _x15 t
  exact c1436 h _x2 _x7 h1 _x14 h0 _x8 _x16 _x17
theorem c5280 (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p false 2 5 := fun t => c470 h _x6 _x4 h2 _x10 t h0
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p false 1 3 := fun t => c252 h _x6 _x4 h2 t _x12 h0
  have h6 : ¬ p false 0 2 := fun t => c464 h _x4 t h0 _x21 _x10 h2
  have h7 : ¬ p false 3 4 := fun t => c836 h _x10 h2 t _x12 h0 _x21
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 0 1 := fun t => c5279 h t _x17 h3 h5 h6 h7 _x10 _x4 h0 _x21 _x7 _x12
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c41 h _x23 h11 _x29 h8 t h4
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c680 h _x4 t _x12 h0 _x21 h13
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c1436 h h6 _x7 t h3 h14 h5 h7 _x17)
  have h16 : ¬ p false 0 5 := fun t => c492 h _x6 t _x10 h2 h15 h0
  have h17 : ¬ p false 3 6 := fun t => c828 h _x10 h2 h15 _x12 t _x21
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  exact c271 h h18 h11 h9 _x36 h19 _x38
theorem c5281 (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : ¬ p true 0 6 := fun t => c5278 h t _x31 _x25 _x36 _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c5280 h t h7 h5 h0 _x36 _x21 _x7 _x12 _x29 _x23 _x38)
  have h9 : ¬ p false 0 1 := fun t => c290 h h7 t h5 h8 _x12 h1
  have h10 : ¬ p false 4 6 := fun t => c846 h h5 h4 t h1 _x12 h8
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  exact c161 h _x23 h11 _x29 h2 h12 _x36
theorem c5282 (_x22 : p true 0 1) (_x6 : p false 0 6) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 2 4 := fun t => c65 h _x23 _x22 _x31 _x38 _x37 t
  have h2 : ¬ p true 5 6 := fun t => c281 h _x23 _x22 _x29 _x38 t _x36
  have h3 : ¬ p true 3 6 := fun t => c293 h _x23 _x22 _x31 _x38 t _x36
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h5 : ¬ p false 2 5 := fun t => c5271 h t _x6 h1 _x36 _x37 _x30 _x21 _x28 _x12 _x29 _x23 _x38
  have h6 : ¬ p false 0 3 := fun t => c5267 h t _x6 h4 _x36 _x37 h0 _x21 _x28 _x12 _x29 _x23 _x38
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h9 : ¬ p true 0 6 := fun t => c279 h t _x22 _x29 _x38 h7 _x36
  have h10 : ¬ p true 4 5 := fun t => c41 h _x23 _x22 _x29 _x37 t h7
  have h11 : ¬ p true 1 6 := fun t => c301 h h8 _x22 t _x36 h7 _x38
  exact c1854 h _x25 _x30 h1 h10 h9 h11 h3 h2
theorem c5283 (_x6 : p false 0 6) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c5281 h t _x25 _x36 _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 4 6 := fun t => c783 h h2 h0 _x36 t h1 _x38
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c252 h _x6 h5 h8 t _x12 h6
  have h10 : ¬ p true 0 1 := fun t => c5282 h t _x6 h2 _x25 _x36 h1 h7 _x21 h0 _x12 _x29 _x23 _x38
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c170 h _x6 h11 h8 t _x12 h6
  have h13 : ¬ p false 0 3 := fun t => c174 h t h11 h8 h4 h6 _x12
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c81 h h14 _x23 h0 h2 t h1
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c724 h _x6 h5 h16 t _x12 h6
  have h18 : ¬ p false 2 5 := fun t => c398 h _x6 h11 h8 h16 t h6
  have h19 : ¬ p false 0 2 := fun t => c400 h t h11 h8 h16 _x21 h6
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c1436 h h19 _x7 t h18 h13 h9 h12 h17)
  have h21 : ¬ p false 0 5 := fun t => c396 h t h11 h8 h20 h6 _x21
  have h22 : ¬ p false 3 6 := fun t => c166 h _x6 h11 h8 h20 _x12 t
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  exact c343 h h23 _x23 _x36 h24 _x29 h2
theorem c5284 (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c5281 h t _x25 _x36 _x21 _x7 _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 4 6 := fun t => c783 h h6 h4 _x36 t h1 _x38
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c5283 h t _x25 _x36 _x21 _x7 _x12 _x29 _x23 _x38
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c379 h h10 t _x38 _x29 h4 _x36
  have h12 : ¬ p true 0 3 := fun t => c363 h h10 t _x38 h6 h4 _x36
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : ¬ p false 1 6 := fun t => c240 h h5 h14 _x12 h0 t h3
  have h16 : ¬ p false 2 4 := fun t => c672 h h13 h14 _x12 t h8 _x21
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  exact c857 h h17 h6 _x38 h1 h18 _x36
theorem c5285 (_x13 : ¬ p false 2 4) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 3 5 := fun t => c844 h h1 _x9 h0 t _x12 _x15
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 0 6 := fun t => c259 h t _x25 _x37 _x29 h3 _x36
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : ¬ p true 0 5 := fun t => c135 h t _x25 h7 h3 _x29 _x38
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c458 h h9 t _x15 h1 _x9 h0
  have h11 : ¬ p false 0 3 := fun t => c360 h h9 t _x12 _x15 h1 h6
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c1436 h h10 _x7 _x13 t h11 _x8 _x16 h2)
  have h14 : ¬ p true 4 6 := fun t => c229 h _x25 h12 _x29 h3 _x36 t
  have h15 : ¬ p false 0 1 := fun t => c398 h h5 t _x9 h0 h13 _x15
  have h16 : ¬ p true 0 1 := fun t => c5251 h t h14 _x32 _x40 _x31 _x25 h4 h7 _x36 _x37 h3 _x29 _x38
  exact c1 h h15 h16
theorem c5286 (_x36 : p true 2 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c5284 h t _x36 _x21 _x7 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 1 5 := fun t => c79 h h5 _x23 h4 t _x38 h1
  have h7 : ¬ p true 4 5 := fun t => c73 h h5 _x23 h4 _x29 _x38 t
  have h8 : ¬ p true 1 6 := fun t => c219 h h5 _x23 _x36 t _x29 h1
  have h9 : ¬ p true 0 6 := fun t => c259 h t h5 h1 _x29 h4 _x36
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h13 : ¬ p false 3 4 := fun t => c836 h h10 h3 t _x12 h0 _x21
  have h14 : ¬ p false 1 3 := fun t => c800 h h3 t _x12 h0 _x21 h11
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c5285 h t h14 h13 h8 h7 h6 h5 _x36 h0 h1 h3 _x7 _x12 _x29 _x38)
  have h16 : ¬ p false 0 1 := fun t => c410 h h12 t h10 h11 h15 h0
  have h17 : ¬ p true 0 1 := fun t => c5270 h h5 t h15 _x36 h1 h3 _x21 h4 _x12 _x23 _x38
  exact c1 h h16 h17
theorem c5287 (_x13 : p false 2 4) (_x6 : p false 0 6) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c800 h _x9 t _x12 _x15 _x21 _x19
  have h1 : ¬ p true 1 5 := fun t => c79 h _x25 _x23 _x28 t _x38 _x37
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c836 h h2 _x9 t _x12 _x15 _x21
  have h4 : ¬ p false 0 1 := fun t => c410 h _x6 t h2 _x19 _x13 _x15
  have h5 : ¬ p false 0 2 := fun t => c442 h _x6 t _x13 _x9 h2 _x21
  have h6 : ¬ p false 0 5 := fun t => c492 h _x6 t h2 _x9 _x13 _x15
  have h7 : ¬ p false 3 6 := fun t => c828 h h2 _x9 _x13 _x12 t _x21
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h11 : ¬ p true 2 5 := fun t => c31 h _x25 h8 _x28 t _x38 _x37
  have h12 : ¬ p true 1 6 := fun t => c319 h h9 _x23 _x28 t h10 _x38
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : ¬ p false 0 4 := fun t => c470 h _x6 t _x9 h2 h13 _x15
  have h16 : ¬ p false 3 5 := fun t => c844 h h14 _x9 _x19 t _x12 _x15
  exact c983 h h4 h5 h15 h6 h0 h3 h16 h7
theorem c5288 (_x32 : ¬ p true 1 6) (_x6 : p false 0 6) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 h0 _x29 _x38 t
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c5287 h t _x6 h6 _x25 h4 h3 h2 _x21 h0 _x12 _x23 _x38
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c135 h t _x25 h8 h0 _x29 _x38
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c800 h h2 t _x12 h4 _x21 h6
  have h12 : ¬ p true 1 5 := fun t => c79 h _x25 _x23 h0 t _x38 h3
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c836 h h13 h2 t _x12 h4 _x21
  have h15 : ¬ p true 2 6 := fun t => c5286 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h17 : ¬ p false 3 5 := fun t => c844 h h16 h2 h6 t _x12 h4
  have h18 : ¬ p false 0 2 := fun t => c458 h h10 t h4 h16 h2 h6
  have h19 : ¬ p false 0 3 := fun t => c360 h h10 t _x12 h4 h16 h13
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c1436 h h18 _x7 h7 t h19 h11 h14 h17)
  have h21 : ¬ p false 0 1 := fun t => c398 h _x6 t h2 h6 h20 h4
  have h22 : ¬ p false 3 6 := fun t => c842 h h16 h2 h6 h20 _x12 t
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1 h h21 t)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : ¬ p true 2 5 := fun t => c31 h _x25 h23 h0 t _x38 h3
  have h26 : ¬ p true 4 6 := fun t => c165 h _x23 h23 _x29 h24 t h8
  have h27 : ¬ p true 0 6 := fun t => c255 h t _x25 h8 h0 _x29 h24
  exact c1905 h h9 h12 h25 h5 h27 _x32 h15 h26
theorem c5289 (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 2 5 := fun t => c31 h _x25 h1 h0 t _x38 _x37
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c470 h _x6 t _x9 _x10 h3 _x15
  have h5 : ¬ p false 1 6 := fun t => c842 h t _x9 _x19 h3 _x12 _x18
  have h6 : ¬ p false 4 6 := fun t => c848 h _x10 _x9 t _x18 _x12 h3
  exact c1280 h _x1 _x7 _x8 h5 h4 _x13 _x16 h6
theorem c5290 (_x6 : p false 0 6) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 h3 _x29 _x38 t
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 1 3 := fun t => c800 h h1 t _x12 h2 _x21 h5
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 1 5 := fun t => c79 h _x25 _x23 h3 t _x38 h7
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c836 h h9 h1 t _x12 h2 _x21
  have h11 : ¬ p false 2 4 := fun t => c5287 h t _x6 h5 _x25 h2 h7 h1 _x21 h3 _x12 _x23 _x38
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c5288 h t _x6 _x25 _x21 _x7 _x12 _x29 _x23 _x38)
  have h13 : ¬ p true 3 6 := fun t => c199 h _x25 _x23 h3 h12 t h7
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c5289 h t h14 h11 _x6 h6 h10 h5 h9 _x25 h2 h7 h1 _x7 _x12 _x38)
  have h16 : ¬ p false 0 3 := fun t => c294 h t h15 h9 _x21 h2 _x12
  have h17 : ¬ p false 3 5 := fun t => c290 h _x6 h15 h9 t _x12 h2
  have h18 : ¬ p false 2 5 := fun t => c398 h _x6 h15 h1 h5 t h2
  have h19 : ¬ p false 0 2 := fun t => c400 h t h15 h1 h5 _x21 h2
  exact c1436 h h19 _x7 h11 h18 h16 h6 h10 h17
theorem c5291 (_x13 : ¬ p false 2 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c846 h _x10 _x9 _x20 _x15 _x12 t
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 0 5 := fun t => c135 h t _x25 h2 h1 _x29 _x38
  have h4 : ¬ p true 3 6 := fun t => c255 h _x27 _x25 h2 h1 _x29 t
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h7 : ¬ p false 0 2 := fun t => c462 h h5 t _x15 _x20 _x9 _x10
  have h8 : ¬ p false 0 3 := fun t => c678 h h5 t _x12 _x15 _x20 _x19
  have h9 : ¬ p false 2 5 := fun t => c848 h _x10 _x9 _x20 h6 _x12 t
  exact c1436 h h7 _x7 _x13 h9 h8 _x8 _x16 h0
theorem c5292 (_x35 : p true 2 5) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c139 h t _x25 _x37 _x29 _x28 _x35
  have h1 : ¬ p true 0 1 := fun t => c31 h _x25 t _x28 _x35 _x38 _x37
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  exact c418 h h2 h3 _x11 _x15 _x13 _x19
theorem c5293 (_x5 : p false 0 5) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 0 4 := fun t => c480 h _x5 t _x13 _x15 _x11 _x10
  have h1 : ¬ p false 0 1 := fun t => c418 h _x5 t _x11 _x15 _x13 _x19
  have h2 : ¬ p false 0 2 := fun t => c462 h _x5 t _x15 _x20 _x9 _x10
  exact c978 h h1 h2 h0 _x6 _x8 _x16 _x17 _x18
theorem c5294 (_x25 : p true 0 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 1 5 := fun t => c79 h _x25 _x23 h4 t _x38 h1
  have h6 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 h4 _x29 _x38 t
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : ¬ p false 3 4 := fun t => c836 h h7 h3 t _x12 h0 _x21
  have h10 : ¬ p false 1 3 := fun t => c800 h h3 t _x12 h0 _x21 h8
  have h11 : ¬ p false 0 6 := fun t => c5290 h t _x25 _x21 _x7 _x12 _x29 _x23 _x38
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c191 h h12 _x23 h4 _x29 h1 t
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 3 5 := fun t => c846 h h7 h3 h14 h0 _x12 t
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c5291 h t h14 h12 h10 h9 h8 h7 _x25 h0 h3 _x7 _x12 _x29 _x38)
  have h17 : ¬ p false 3 6 := fun t => c828 h h7 h3 h16 _x12 t _x21
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c199 h _x25 _x23 h4 t h18 h1
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p true 2 5 := fun t => c5292 h t h20 h16 h8 _x25 h0 h1 h4 _x29 _x38
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h23 : ¬ p false 0 5 := fun t => c5293 h t h20 h17 h16 h15 h14 h11 h10 h9 h8 h7 h0 h3
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c2865 h h15 h8 h17 h9 h10 h23 h14 h11 h22 t h20)
  have h25 : ¬ p false 0 2 := fun t => c464 h h24 t h0 _x21 h7 h3
  have h26 : ¬ p false 0 1 := fun t => c414 h h24 t h7 _x21 h0 h16
  exact c973 h h26 h25 h23 h11 h10 h9 h15 h17
theorem c5295 (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c973 h _x1 _x2 _x5 t _x8 _x16 _x17 _x18)
  have h6 : ¬ p true 2 4 := fun t => c27 h h4 h0 _x28 t _x37 _x38
  have h7 : ¬ p true 1 6 := fun t => c319 h h4 _x23 _x28 t h1 _x38
  have h8 : ¬ p true 5 6 := fun t => c313 h h4 _x23 _x28 _x29 h1 t
  have h9 : ¬ p false 2 5 := fun t => c470 h h5 h2 h3 _x10 t _x15
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c1855 h _x25 _x30 h6 _x40 t h7 _x36 h8)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  exact c267 h h10 h0 _x28 h11 _x38 h1
theorem c5296 (_x5 : p false 0 5) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x10 : p false 1 5) (_x13 : p false 2 4) (_x25 : ¬ p true 0 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 0 6 := fun t => c492 h t _x5 _x10 h1 _x13 _x15
  have h3 : ¬ p false 1 6 := fun t => c480 h _x5 h0 _x13 _x15 t _x10
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h6 : ¬ p true 5 6 := fun t => c311 h h4 _x23 _x28 _x29 _x38 t
  have h7 : ¬ p true 4 6 := fun t => c191 h h4 _x23 _x28 _x29 _x37 t
  have h8 : ¬ p true 1 5 := fun t => c315 h h4 _x23 _x28 t _x38 _x39
  have h9 : ¬ p true 2 4 := fun t => c147 h h4 _x22 _x28 t _x37 _x39
  have h10 : ¬ p true 2 5 := fun t => c267 h h4 _x22 _x28 t _x38 _x39
  have h11 : ¬ p true 0 5 := fun t => c319 h t _x23 _x28 h5 _x39 _x38
  exact c1805 h _x25 _x30 h9 h7 h11 h8 h10 h6
theorem c5297 (_x10 : p false 1 5) (_x19 : p false 4 5) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x13 : p false 2 4) (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 0 2 := fun t => c464 h h0 t _x15 _x21 _x10 h1
  have h3 : ¬ p false 3 6 := fun t => c828 h _x10 h1 _x13 _x12 t _x21
  have h4 : ¬ p false 0 1 := fun t => c414 h h0 t _x10 _x21 _x15 _x13
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h7 : ¬ p false 0 5 := fun t => c5296 h t h6 h5 _x10 _x13 _x25 _x15 _x37 _x30 _x28 _x29 _x23 _x38
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c319 h h8 _x23 _x28 t h5 _x38
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p true 4 5 := fun t => c71 h h8 _x23 _x28 _x29 _x37 t
  have h12 : ¬ p false 3 5 := fun t => c844 h h10 h1 _x19 t _x12 _x15
  exact c5295 h h7 h12 h11 h4 h3 h2 _x10 _x8 _x16 _x25 _x36 _x15 _x37 _x30 _x28 _x29 _x23 _x38
theorem c5298 (_x39 : p true 3 6) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c315 h t _x23 _x28 _x31 _x38 _x39
  have h1 : ¬ p true 5 6 := fun t => c317 h _x24 _x23 _x28 _x31 t _x39
  exact c1855 h _x25 _x30 _x34 _x40 h0 _x32 _x36 h1
theorem c5299 (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c5298 h t _x32 _x34 _x40 _x31 _x24 _x25 _x36 _x30 _x28 _x23 _x38
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1856 h _x25 _x30 _x34 _x40 t _x32 _x36 h0)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c1852 h _x25 _x30 _x34 _x40 _x32 _x36 h0 t)
  exact c311 h h1 _x23 _x28 _x29 _x38 h2
theorem c5300 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x19 : p false 4 5) (_x8 : ¬ p false 1 3) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 0 4 := fun t => c5294 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : ¬ p false 0 3 := fun t => c680 h h2 t _x12 h3 _x21 _x19
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p true 4 5 := fun t => c81 h h5 _x23 h6 h7 t h0
  have h9 : ¬ p true 2 6 := fun t => c5286 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h10 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h13 : ¬ p true 2 4 := fun t => c125 h h12 h5 h0 t h6 h7
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c5299 h t h13 h8 h7 h5 h1 h9 h10 h6 _x29 _x23 _x38)
  have h15 : ¬ p true 5 6 := fun t => c321 h h5 _x23 h6 h14 t _x38
  have h16 : ¬ p true 3 6 := fun t => c319 h h12 _x23 h6 h14 t _x38
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c1853 h h1 h10 h13 h8 t h9 h16 h15)
  have h19 : ¬ p false 0 2 := fun t => c632 h h2 t _x12 h17 _x21 _x19
  have h20 : ¬ p true 2 5 := fun t => c335 h h18 _x23 t _x38 _x29 h14
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 0 6 := fun t => c722 h t h2 _x19 h21 _x12 h17
  have h23 : ¬ p false 1 6 := fun t => c842 h t h11 _x19 h21 _x12 h17
  exact c874 h h19 h4 _x5 h22 _x7 _x8 _x10 h23
theorem c5301 (_x19 : p false 4 5) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c5294 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 2 6 := fun t => c5286 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 0 3 := fun t => c680 h h1 t _x12 h3 _x21 _x19
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p false 1 5 := fun t => c5297 h t _x19 _x8 _x16 _x13 h0 h2 h3 h4 h5 _x21 h7 _x12 _x29 _x23 _x38
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c81 h h9 _x23 h7 h11 t h4
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5300 h t h10 _x19 _x8 _x21 _x7 _x12 _x29 _x23 _x38)
  have h14 : ¬ p false 0 1 := fun t => c396 h h13 t h6 _x13 h3 _x21
  have h15 : ¬ p false 3 6 := fun t => c708 h h13 h1 _x13 _x12 t _x21
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : ¬ p true 2 4 := fun t => c65 h _x23 h16 h11 _x38 h4 t
  have h19 : ¬ p true 0 6 := fun t => c315 h t _x23 h7 h11 _x38 h17
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c5298 h h17 t h18 h12 h11 h9 h0 h2 h5 h7 _x23 _x38)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h22 : ¬ p true 2 5 := fun t => c305 h _x23 h16 h20 h17 _x38 t
  have h23 : ¬ p false 3 5 := fun t => c706 h h21 h1 _x13 _x12 t _x21
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c1223 h h14 _x7 h10 t h8 _x16 h23 h15)
  exact c496 h h21 h13 h24 _x13 h6 h25
theorem c5302 (_x40 : p true 4 5) (_x13 : p false 2 4) (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 0 5 := fun t => c71 h t _x23 _x28 _x29 _x37 _x40
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 0 1 := fun t => c396 h h3 t h1 _x13 _x15 _x21
  have h5 : ¬ p false 3 6 := fun t => c708 h h3 h0 _x13 _x12 t _x21
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : ¬ p true 2 4 := fun t => c45 h _x23 h6 _x29 _x38 _x40 t
  have h9 : ¬ p true 2 5 := fun t => c41 h _x23 h6 _x29 _x37 _x40 t
  have h10 : ¬ p false 1 5 := fun t => c5296 h h3 h6 h7 t _x13 _x25 _x15 _x37 _x30 _x28 _x29 _x23 _x38
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c81 h t _x23 _x28 h11 _x40 _x37
  have h13 : ¬ p true 0 6 := fun t => c531 h t h6 h11 _x40 _x37 h7
  have h14 : ¬ p true 2 3 := fun t => c69 h _x23 h6 h11 _x40 _x37 t
  exact c937 h h12 _x25 h2 h13 h14 h8 h9 _x36
theorem c5303 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c5294 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 2 6 := fun t => c5286 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 4 5 := fun t => c5302 h t _x13 h0 h2 h3 h4 h5 _x21 h7 _x12 _x29 _x23 _x38
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c800 h h6 t _x12 h3 _x21 h9
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c5301 h h9 h10 t _x13 _x21 _x7 _x12 _x29 _x23 _x38)
  have h12 : ¬ p false 1 5 := fun t => c836 h t h6 h11 _x12 h3 _x21
  have h13 : ¬ p false 0 5 := fun t => c716 h t h1 h11 _x12 h3 _x21
  exact c5300 h h13 h12 h9 h10 _x21 _x7 _x12 _x29 _x23 _x38
theorem c5304 (_x19 : p false 4 5) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 0 4 := fun t => c5294 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : ¬ p false 2 4 := fun t => c5303 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c95 h t _x23 h5 h3 _x29 _x31
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c716 h h7 h2 t _x12 h0 _x21
  have h9 : ¬ p true 0 1 := fun t => c65 h _x23 t _x31 _x38 h3 h5
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c276 h h7 h10 t _x12 h0 _x21
  have h12 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p false 0 2 := fun t => c400 h t h10 h13 _x19 _x21 h0
  have h16 : ¬ p false 4 6 := fun t => c5060 h t h10 _x7 h8 h7 h11 h13 h2 _x12 h15 h0 h4
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : ¬ p true 0 6 := fun t => c191 h t _x23 h14 _x29 h3 h17
  have h19 : ¬ p true 3 6 := fun t => c763 h _x31 h14 h5 h17 t _x38
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : ¬ p false 2 5 := fun t => c722 h h20 h2 _x19 t _x12 h21
  exact c5061 h h22 h21 h17 _x7 h8 h7 h11 h13 h2 h14 _x12 h15 _x38 h0 h4
theorem c5305 (_x10 : ¬ p false 1 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c5303 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : ¬ p true 0 4 := fun t => c5294 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : ¬ p true 0 1 := fun t => c65 h _x23 t h8 _x38 h5 h1
  have h10 : ¬ p true 0 5 := fun t => c95 h t _x23 h1 h5 _x29 h8
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : ¬ p false 1 3 := fun t => c276 h h12 h11 t _x12 h4 _x21
  have h14 : ¬ p false 3 4 := fun t => c716 h h12 h3 t _x12 h4 _x21
  have h15 : ¬ p false 4 5 := fun t => c5304 h t h8 _x21 _x7 _x12 _x29 _x23 _x38
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c97 h t _x23 h1 h16 h8 _x29
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c240 h h3 h18 _x12 h4 t h7
  have h20 : ¬ p false 4 6 := fun t => c174 h h18 h11 h7 t h4 _x12
  exact c1262 h _x7 h13 _x10 h19 h0 h14 h15 h20
theorem c5306 (_x40 : p true 4 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c5294 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c5305 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h6 : ¬ p false 0 2 := fun t => c464 h h3 t h4 _x21 h5 h1
  have h7 : ¬ p false 3 4 := fun t => c836 h h5 h1 t _x12 h4 _x21
  have h8 : ¬ p false 2 4 := fun t => c5303 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 0 5 := fun t => c71 h t _x23 h11 _x29 h10 _x40
  have h13 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 _x40 h9
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h16 : ¬ p false 1 3 := fun t => c276 h h14 h15 t _x12 h4 _x21
  have h17 : ¬ p false 0 3 := fun t => c294 h t h15 h5 _x21 h4 _x12
  have h18 : ¬ p false 4 6 := fun t => c5060 h t h15 _x7 h7 h14 h16 h1 h3 _x12 h6 h4 h8
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 0 6 := fun t => c191 h t _x23 h11 _x29 h10 h19
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h22 : ¬ p false 2 5 := fun t => c470 h h21 h3 h1 h5 t h4
  have h23 : ¬ p false 3 5 := fun t => c290 h h21 h15 h5 t _x12 h4
  exact c1436 h h6 _x7 h8 h22 h17 h16 h7 h23
theorem c5307 (_x1 : p false 0 1) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x13 : ¬ p false 2 4) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 4 6 := fun t => c5060 h t _x1 _x7 _x16 _x5 _x8 _x9 _x4 _x12 _x2 _x15 _x13
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c191 h t _x23 h0 _x29 _x37 h2
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p false 2 5 := fun t => c470 h h4 _x4 _x9 _x10 t _x15
  have h6 : ¬ p false 3 5 := fun t => c290 h h4 _x1 _x10 t _x12 _x15
  exact c1436 h _x2 _x7 _x13 h5 _x3 _x8 _x16 h6
theorem c5308 (_x41 : p true 4 6) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 0 4 := fun t => c5294 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c5303 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c5305 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h8 : ¬ p false 3 4 := fun t => c836 h h7 h1 t _x12 h3 _x21
  have h9 : ¬ p false 0 2 := fun t => c464 h h5 t h3 _x21 h7 h1
  have h10 : ¬ p true 4 5 := fun t => c5306 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c800 h h1 t _x12 h3 _x21 h11
  have h13 : ¬ p false 0 3 := fun t => c680 h h5 t _x12 h3 _x21 h11
  have h14 : ¬ p false 0 1 := fun t => c5307 h t _x5 h13 h12 h9 h8 h7 h6 h5 h3 h2 h1 _x7 _x12 _x29 _x23
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : ¬ p true 0 6 := fun t => c191 h t _x23 h17 _x29 h2 _x41
  have h19 : ¬ p true 3 6 := fun t => c165 h _x23 h15 _x29 t _x41 h16
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : ¬ p false 2 5 := fun t => c470 h h20 h5 h1 h7 t h3
  exact c5061 h h22 h21 _x41 _x7 h8 _x5 h12 h1 h5 h17 _x12 h9 _x38 h3 h6
theorem c5309 (_x5 : p false 0 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c5294 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 4 5 := fun t => c5306 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c680 h h1 t _x12 h2 _x21 h4
  have h6 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c800 h h7 t _x12 h2 _x21 h4
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c5305 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h10 : ¬ p false 0 2 := fun t => c464 h h1 t h2 _x21 h9 h7
  have h11 : ¬ p false 3 4 := fun t => c836 h h9 h7 t _x12 h2 _x21
  have h12 : ¬ p false 2 4 := fun t => c5303 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : ¬ p false 0 1 := fun t => c5307 h t _x5 h5 h8 h10 h11 h9 h12 h1 h2 h14 h7 _x7 _x12 _x29 _x23
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c5308 h t _x5 _x21 _x7 _x12 _x29 _x23 _x38
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p false 3 5 := fun t => c846 h h9 h7 h19 h2 _x12 t
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c1436 h h10 _x7 h12 t h5 h8 h11 h20)
  have h22 : ¬ p false 0 6 := fun t => c470 h t h1 h7 h9 h21 h2
  have h23 : ¬ p false 3 6 := fun t => c728 h _x5 h1 h19 t _x12 h21
  have h24 : p true 0 6 := Classical.byContradiction (fun t => c6 h h22 t)
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  exact c147 h h24 h17 h15 h13 h14 h25
theorem c5310 (_x20 : p false 4 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x13 : ¬ p false 2 4) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c846 h _x10 _x9 _x20 _x15 _x12 t
  have h1 : ¬ p false 2 5 := fun t => c408 h _x4 _x1 _x10 t _x15 _x20
  exact c1436 h _x2 _x7 _x13 h1 _x3 _x8 _x16 h0
theorem c5311 (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 1 4 := fun t => c5172 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c5227 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c5276 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 0 4 := fun t => c5294 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c5303 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c5305 h t _x21 _x7 _x12 _x29 _x23 _x38)
  have h10 : ¬ p false 3 4 := fun t => c836 h h9 h2 t _x12 h4 _x21
  have h11 : ¬ p false 0 2 := fun t => c464 h h6 t h4 _x21 h9 h2
  have h12 : ¬ p true 4 5 := fun t => c5306 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c800 h h2 t _x12 h4 _x21 h13
  have h15 : ¬ p false 0 3 := fun t => c680 h h6 t _x12 h4 _x21 h13
  have h16 : ¬ p false 0 5 := fun t => c5309 h t _x21 _x7 _x12 _x29 _x23 _x38
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c27 h h17 t h0 h8 h3 _x38
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c5310 h t h19 h15 h14 h11 h10 h9 h7 h6 h4 h2 _x7 _x12
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h22 : ¬ p true 0 6 := fun t => c191 h t _x23 h0 _x29 h3 h21
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h22)
  have h24 : ¬ p false 2 5 := fun t => c470 h h23 h6 h2 h9 t h4
  have h25 : ¬ p false 3 5 := fun t => c290 h h23 h19 h9 t _x12 h4
  exact c1436 h h11 _x7 h7 h24 h15 h14 h10 h25
theorem c5312 (_x16 : ¬ p false 3 4) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c846 h _x10 _x9 _x20 _x15 _x12 t
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 1 6 := fun t => c755 h t h3 h1 h4 _x38 h2
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c240 h _x4 t _x12 _x15 h6 _x9
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c1436 h t _x7 _x13 _x14 h7 _x8 _x16 h0)
  have h9 : ¬ p false 3 6 := fun t => c208 h _x4 h8 _x12 t h6 _x9
  have h10 : ¬ p false 4 5 := fun t => c460 h _x4 h8 _x15 h6 _x10 t
  have h11 : ¬ p false 0 5 := fun t => c462 h t h8 _x15 _x20 _x9 _x10
  exact c1673 h h7 _x8 _x16 h9 h11 _x14 h10 _x21
theorem c5313 (_x4 : p false 0 4) (_x15 : p false 2 6) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h3 t h2 _x38
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c846 h _x10 _x9 h5 _x15 _x12 t
  have h7 : ¬ p true 0 6 := fun t => c311 h t _x23 h0 _x29 _x38 h2
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c252 h h8 _x4 _x9 t _x12 _x15
  have h10 : ¬ p false 2 5 := fun t => c470 h h8 _x4 _x9 _x10 t _x15
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c5312 h t h10 h9 _x4 _x15 h5 _x13 _x9 _x10 h1 _x7 _x12 _x38)
  have h12 : ¬ p false 0 5 := fun t => c5056 h h11 t _x29 _x9 h8 _x12 _x23 _x38 _x15 h3
  have h13 : ¬ p false 0 1 := fun t => c170 h h8 t _x9 h11 _x12 _x15
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c1330 h h13 _x7 h9 t h12 h10 h6 h1)
  have h16 : ¬ p true 4 5 := fun t => c45 h _x23 h14 _x29 _x38 t h3
  have h17 : ¬ p false 4 5 := fun t => c860 h h15 _x10 t h11 _x12 _x15
  exact c19 h h17 h16
theorem c5314 (_x15 : p false 2 6) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h3 t h2 _x38
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 0 6 := fun t => c311 h t _x23 h0 _x29 _x38 h2
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c846 h _x10 _x9 h5 _x15 _x12 t
  have h9 : ¬ p false 0 4 := fun t => c5313 h t _x15 _x13 _x9 _x10 _x7 _x12 _x29 _x23 _x38
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c73 h h10 _x23 h0 _x29 _x38 t
  have h12 : ¬ p true 1 5 := fun t => c5055 h h10 _x29 h0 h7 _x12 _x23 _x38 _x15 h3 t
  have h13 : ¬ p true 0 5 := fun t => c135 h t h10 h3 h0 _x29 _x38
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h16 : ¬ p false 1 3 := fun t => c798 h _x10 t _x12 _x15 h5 h14
  have h17 : ¬ p false 3 4 := fun t => c740 h h7 h15 h14 t _x12 _x15
  have h18 : ¬ p false 0 2 := fun t => c462 h h15 t _x15 h5 _x9 _x10
  have h19 : ¬ p false 0 3 := fun t => c678 h h15 t _x12 _x15 h5 h14
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c1436 h h18 _x7 _x13 t h19 h16 h17 h8)
  have h22 : ¬ p true 1 6 := fun t => c755 h t h0 h3 h20 _x38 h2
  have h23 : ¬ p true 2 6 := fun t => c667 h h10 _x23 t h2 _x38 h20
  have h24 : ¬ p false 0 1 := fun t => c398 h h7 t _x9 h14 h21 _x15
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c1905 h h13 h12 t h11 h6 h22 h23 h4)
  have h26 : p true 0 1 := Classical.byContradiction (fun t => c1 h h24 t)
  exact c31 h h10 h26 h0 h25 _x38 h20
theorem c5315 (_x25 : p true 0 4) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c817 h t _x29 _x38 _x42 _x36 _x34
  have h1 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 _x42 _x36
  have h2 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t _x42 _x38
  have h3 : ¬ p true 0 6 := fun t => c311 h t _x23 _x28 _x29 _x38 _x42
  have h4 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 _x28 _x29 _x38 t
  have h5 : ¬ p true 0 5 := fun t => c135 h t _x25 _x34 _x28 _x29 _x38
  have h6 : ¬ p true 0 3 := fun t => c697 h _x25 t _x38 _x42 _x36 _x34
  have h7 : ¬ p true 3 4 := fun t => c667 h _x25 _x23 _x36 _x42 _x38 t
  exact c1043 h h1 h6 h5 h3 h0 h7 h4 h2
theorem c5316 (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x4 : p false 0 4) (_x30 : ¬ p true 1 4) (_x15 : ¬ p false 2 6) (_x41 : ¬ p true 4 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 h2 h3
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 0 6 := fun t => c311 h t _x23 h7 _x29 _x38 h2
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 3 6 := fun t => c530 h h9 h5 _x10 h0 h10 t
  have h12 : ¬ p false 2 5 := fun t => c58 h _x4 h5 _x10 t _x12 h10
  have h13 : ¬ p false 0 2 := fun t => c68 h t h5 _x10 h0 h10 _x12
  have h14 : ¬ p false 3 5 := fun t => c526 h h9 h5 _x10 t h10 h6
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h16 : ¬ p true 0 5 := fun t => c313 h t _x23 h7 _x29 h15 h2
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c1043 h h4 t h16 h8 _x30 _x37 _x40 _x41)
  have h19 : ¬ p false 1 3 := fun t => c610 h h9 h17 _x10 t h10 h6
  have h20 : ¬ p true 1 6 := fun t => c321 h h18 _x23 h7 t h2 _x38
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c1424 h h13 _x7 h12 _x15 t h19 h14 h11)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  exact c568 h h17 h21 h10 h6 h22 _x10
theorem c5317 (_x16 : p false 3 4) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c530 h _x6 _x1 _x10 _x19 _x16 t
  have h1 : ¬ p false 2 5 := fun t => c58 h _x4 _x1 _x10 t _x12 _x16
  have h2 : ¬ p false 0 2 := fun t => c68 h t _x1 _x10 _x19 _x16 _x12
  have h3 : ¬ p false 3 5 := fun t => c526 h _x6 _x1 _x10 t _x16 _x20
  have h4 : ¬ p false 1 3 := fun t => c620 h _x6 _x5 _x19 _x16 t _x11
  have h5 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 _x19 _x10 _x11
  exact c1424 h h2 _x7 h1 _x15 h5 h4 h3 h0
theorem c5318 (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x42 : p true 5 6) (_x7 : ¬ p false 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 1 6 := fun t => c755 h t h1 h0 _x37 _x38 _x42
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 4 6 := fun t => c765 h _x29 h1 h0 t _x42 _x38
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c5246 h _x8 _x13 _x14 _x10 _x4 t _x6 _x16 _x15 _x9 _x7)
  have h9 : ¬ p false 0 2 := fun t => c4176 h _x14 _x38 _x5 _x4 h8 t _x1
  have h10 : ¬ p false 3 5 := fun t => c3600 h _x37 h3 _x29 _x42 t h4 h7 h1 h8 _x1
  have h11 : ¬ p false 3 6 := fun t => c582 h _x5 h8 t h6 _x9 _x10
  exact c1417 h h9 _x13 _x14 _x15 _x8 _x16 h10 h11
theorem c5319 (_x14 : p false 2 5) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c5317 h t _x5 _x11 _x19 _x4 _x1 _x15 _x20 _x10 _x6 _x7 _x12
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c5252 h _x14 _x1 _x19 _x20 _x5 _x11 t _x6 h0 _x15 _x9 _x7 _x12)
  exact c120 h _x4 h1 _x12 _x14 _x10 _x9
theorem c5320 (_x5 : p false 0 5) (_x37 : p true 3 4) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x42 : p true 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 1 6 := fun t => c755 h t h1 h0 _x37 _x38 _x42
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c765 h _x29 h1 h0 t _x42 _x38
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c5317 h t _x5 h3 _x19 _x4 _x1 _x15 h5 _x10 _x6 _x7 _x12
  have h7 : ¬ p false 2 5 := fun t => c5319 h t _x5 h3 _x19 _x4 _x1 _x15 h5 _x9 _x10 _x6 _x7 _x12
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c5254 h _x13 h7 _x1 _x19 h5 _x5 t _x6 h6 _x15 _x9 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c5318 h h7 t h6 _x5 _x37 _x4 _x1 _x15 _x13 _x9 _x10 _x6 _x42 _x7 _x29 _x38)
  exact c558 h _x5 h8 h9 h3 h5 _x19
theorem c5321 (_x40 : ¬ p true 4 5) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p false 2 6 := fun t => c5314 h t _x13 _x9 _x10 _x7 _x12 _x29 _x23 _x38
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c5315 h t h5 h3 h2 h0 _x29 _x23 _x38
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 h2 h5
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : ¬ p true 1 4 := fun t => c817 h t _x29 _x38 h2 h5 h3
  have h11 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h3 t h2 _x38
  have h12 : ¬ p true 0 6 := fun t => c311 h t _x23 h0 _x29 _x38 h2
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c5316 h t _x40 h7 h10 h4 h11 _x10 _x7 _x12 _x29 _x23 _x38)
  have h16 : ¬ p true 1 6 := fun t => c755 h t h0 h3 h15 _x38 h2
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c5320 h t h15 h14 h7 h9 h4 _x13 _x9 _x10 h13 h2 _x7 _x12 _x29 _x38
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c313 h h19 _x23 h0 _x29 t h2
  have h21 : ¬ p true 0 3 := fun t => c349 h h19 t _x29 h0 h5 h2
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  exact c580 h h7 h23 h22 h17 _x10 h14
theorem c5322 (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c311 h t _x23 h0 _x29 _x38 h2
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h5 t h2 _x38
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c5314 h t _x13 _x9 _x10 _x7 _x12 _x29 _x23 _x38
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 h2 h9
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c5321 h t _x13 _x9 _x10 _x7 _x12 _x29 _x23 _x38)
  have h13 : ¬ p true 3 4 := fun t => c789 h _x29 h0 h9 h2 h12 t
  have h14 : ¬ p true 1 6 := fun t => c815 h t _x29 _x38 h12 h5 h9
  have h15 : ¬ p true 3 6 := fun t => c761 h _x29 h0 h5 h12 h2 t
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h19 : ¬ p false 3 5 := fun t => c526 h h4 h11 _x10 t h16 h7
  have h20 : ¬ p false 0 2 := fun t => c188 h t h11 h17 h7 h16 _x12
  have h21 : ¬ p false 0 5 := fun t => c612 h h4 t _x10 _x9 h16 h18
  have h22 : ¬ p false 4 5 := fun t => c530 h h4 h11 _x10 t h16 h18
  exact c1523 h h20 _x7 _x13 h8 h21 h19 h22 h1
theorem c5323 (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 1 6 := fun t => c321 h h3 _x23 h2 t h1 _x38
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : ¬ p true 0 5 := fun t => c313 h t _x23 h2 _x29 h6 h1
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p true 0 4 := fun t => c73 h t _x23 h2 _x29 _x38 _x40
  have h11 : ¬ p true 4 6 := fun t => c785 h _x29 h2 h9 t _x40 _x38
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : ¬ p false 1 3 := fun t => c136 h h8 h12 _x13 _x12 t _x10
  have h15 : ¬ p false 0 2 := fun t => c448 h h8 t _x13 h13 h5 _x10
  exact c1424 h h15 _x7 _x14 _x15 _x3 h14 _x17 _x18
theorem c5324 (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c5322 h t _x9 _x10 _x7 _x12 _x29 _x23 _x38)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p true 0 6 := fun t => c311 h t _x23 h1 _x29 _x38 h3
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 h3 h6
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c166 h h5 h8 _x9 h0 _x12 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c313 h t _x23 h1 _x29 h10 h3
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c118 h h12 t _x12 h0 _x9 _x10
  have h14 : ¬ p false 3 5 := fun t => c46 h h12 h8 _x9 h0 _x12 t
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 1 6 := fun t => c321 h h15 _x23 h1 t h3 _x38
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 2 5 := fun t => c496 h h5 h12 t h0 _x9 h17
  have h19 : ¬ p true 4 5 := fun t => c5323 h t h18 h14 h13 h9 _x15 h0 _x10 _x7 _x12 _x29 _x23 _x38
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c34 h h12 h8 t _x12 h0 h20
  have h22 : ¬ p false 0 2 := fun t => c446 h h5 t h0 h20 _x10 h17
  exact c1424 h h22 _x7 h18 _x15 h13 h21 h14 h9
theorem c5325 (_x14 : p false 2 5) (_x22 : p true 0 1) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x42 : p true 5 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c470 h _x6 t _x9 _x10 _x14 _x15
  have h1 : ¬ p false 4 6 := fun t => c848 h _x10 _x9 t _x18 _x12 _x14
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  exact c509 h h2 _x22 _x29 _x38 _x42 h3
theorem c5326 (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c1330 h _x1 _x7 t _x11 _x5 _x14 _x17 _x21)
  have h4 : ¬ p true 0 3 := fun t => c321 h t _x23 h1 h2 h0 _x38
  have h5 : ¬ p false 0 3 := fun t => c230 h _x6 t h3 _x9 _x13 _x15
  exact c3 h h5 h4
theorem c5327 (_x9 : p false 1 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c311 h t _x23 h0 _x29 _x38 h2
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c5322 h t _x9 _x10 _x7 _x12 _x29 _x23 _x38)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c5324 h t _x9 _x10 _x7 _x12 _x29 _x23 _x38)
  have h7 : ¬ p false 0 5 := fun t => c492 h h4 t _x10 _x9 h5 h6
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c313 h h8 _x23 h0 _x29 t h2
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c166 h h4 t _x9 h5 _x12 h10
  have h12 : ¬ p false 3 5 := fun t => c832 h _x10 _x9 h5 h6 h10 t
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : ¬ p true 2 6 := fun t => c281 h _x23 h13 _x29 _x38 h2 t
  have h15 : ¬ p false 2 5 := fun t => c5325 h t h13 h10 h6 _x9 _x10 h4 h2 _x12 _x29 _x38
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c5326 h t h15 h12 h11 h7 h6 h5 _x9 h4 h1 _x7 _x23 _x38)
  have h18 : ¬ p false 0 3 := fun t => c238 h h4 t _x12 h5 _x9 h17
  have h19 : ¬ p false 4 5 := fun t => c858 h h17 _x10 t h5 _x12 h10
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h22 : ¬ p true 1 6 := fun t => c321 h h20 _x23 h0 t h2 _x38
  have h23 : ¬ p true 0 4 := fun t => c73 h t _x23 h0 _x29 _x38 h21
  have h24 : ¬ p true 1 4 := fun t => c77 h h20 _x23 h0 t h21 _x38
  have h25 : ¬ p true 2 4 := fun t => c45 h _x23 h13 _x29 _x38 h21 t
  have h26 : ¬ p true 3 4 := fun t => c41 h _x23 h13 _x29 t h21 h16
  exact c1861 h h23 h24 h25 h26 h3 h22 h14 h9
theorem c5328 (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 1 4 := fun t => c5327 h t _x10 _x7 _x12 _x29 _x23 _x38
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 4 6 := fun t => c433 h h5 _x23 h4 h3 t h1
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 3 4 := fun t => c75 h h5 _x23 h4 h3 t _x38
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p true 2 4 := fun t => c91 h h5 _x23 t h3 _x29 _x38
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p true 3 6 := fun t => c313 h h5 _x23 h4 _x29 t h1
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p true 0 6 := fun t => c311 h t _x23 h4 _x29 _x38 h1
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c856 h _x11 _x10 t h9 h11 _x15
  have h17 : ¬ p false 4 5 := fun t => c858 h _x11 _x10 t h11 _x12 h13
  have h18 : ¬ p false 2 5 := fun t => c850 h _x11 _x10 t _x12 h9 h7
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c1336 h _x1 _x7 t h2 _x5 h18 h16 h17)
  have h21 : ¬ p true 0 4 := fun t => c73 h t _x23 h4 _x29 _x38 h19
  have h22 : ¬ p false 0 4 := fun t => c256 h h15 t h11 _x12 h20 _x11
  exact c4 h h22 h21
theorem c5329 (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1323 h _x1 _x7 _x9 _x11 _x5 _x17 t _x21)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c1325 h _x1 _x7 _x9 _x11 _x5 t _x17 _x21)
  exact c686 h _x6 _x3 _x16 h0 h1 _x15
theorem c5330 (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 1 4 := fun t => c5327 h t _x10 _x7 _x12 _x29 _x23 _x38
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 4 6 := fun t => c433 h h5 _x23 h4 h3 t h1
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 3 4 := fun t => c75 h h5 _x23 h4 h3 t _x38
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p true 2 4 := fun t => c91 h h5 _x23 t h3 _x29 _x38
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p true 0 6 := fun t => c311 h t _x23 h4 _x29 _x38 h1
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c5328 h t _x1 _x5 _x15 _x10 _x7 _x12 _x29 _x23 _x38
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c321 h t _x23 h4 h15 h1 _x38
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c5329 h t h17 h14 _x1 h9 _x5 _x15 h2 h13 h0 _x7)
  have h19 : ¬ p false 2 5 := fun t => c690 h h13 h17 h18 t h11 h7
  have h20 : ¬ p false 4 5 := fun t => c694 h h13 h17 h18 t h11 _x15
  exact c1324 h _x1 _x7 h2 h14 _x5 h19 h20 h0
theorem c5331 (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c5327 h t _x10 _x7 _x12 _x29 _x23 _x38
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c311 h t _x23 h2 _x29 _x38 h4
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 3 6 := fun t => c313 h h7 _x23 h2 _x29 t h4
  have h9 : ¬ p true 2 4 := fun t => c91 h h7 _x23 t h1 _x29 _x38
  have h10 : ¬ p true 4 6 := fun t => c433 h h7 _x23 h2 h1 t h4
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c5330 h t _x5 _x15 _x10 _x7 _x12 _x29 _x23 _x38)
  have h15 : ¬ p false 4 5 := fun t => c410 h h6 h14 _x10 t h12 _x15
  have h16 : ¬ p false 3 5 := fun t => c290 h h6 h14 _x10 t _x12 _x15
  have h17 : ¬ p false 2 5 := fun t => c286 h h6 h14 _x10 t _x12 h11
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h19 : ¬ p false 0 4 := fun t => c5119 h h14 h16 h17 h13 h11 h6 _x5 h12 h15 t _x7 _x12
  have h20 : ¬ p true 0 4 := fun t => c73 h t _x23 h2 _x29 _x38 h18
  exact c4 h h19 h20
theorem c5332 (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x8 : ¬ p false 1 3) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x10 : p false 1 5) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c1312 h _x7 _x8 _x9 t _x14 _x17 _x19 _x21)
  have h4 : ¬ p true 0 3 := fun t => c77 h t _x23 h1 h0 h2 _x38
  have h5 : ¬ p false 0 3 := fun t => c360 h _x5 t _x12 _x15 h3 _x10
  exact c3 h h5 h4
theorem c5333 (_x19 : p false 4 5) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 4 := fun t => c410 h _x6 _x1 _x10 _x19 t _x15
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c5070 h _x21 _x7 _x9 _x29 _x12 t _x38 h2)
  have h5 : ¬ p true 4 6 := fun t => c765 h _x29 h1 h3 t h0 _x38
  have h6 : ¬ p false 4 6 := fun t => c412 h h4 _x1 _x10 _x19 t _x15
  exact c20 h h6 h5
theorem c5334 (_x1 : p false 0 1) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c311 h t _x23 h0 _x29 _x38 h2
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5331 h t _x15 _x10 _x7 _x12 _x29 _x23 _x38)
  have h6 : ¬ p false 1 3 := fun t => c372 h h4 h5 _x10 t _x12 _x15
  have h7 : ¬ p false 1 4 := fun t => c5327 h t _x10 _x7 _x12 _x29 _x23 _x38
  have h8 : ¬ p false 3 5 := fun t => c290 h h4 _x1 _x10 t _x12 _x15
  have h9 : ¬ p false 4 5 := fun t => c5333 h t _x1 _x15 h7 _x10 h4 h1 _x7 _x12 _x29 _x38
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c5332 h h9 t h8 h6 h5 _x15 h7 _x10 h1 _x7 _x12 _x23 _x38)
  have h12 : ¬ p true 0 4 := fun t => c73 h t _x23 h0 _x29 _x38 h10
  have h13 : ¬ p false 3 6 := fun t => c286 h h4 _x1 _x10 h11 _x12 t
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : ¬ p false 3 4 := fun t => c58 h h14 _x1 _x10 h11 _x12 t
  have h17 : ¬ p false 4 6 := fun t => c408 h h14 _x1 _x10 h11 _x15 t
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  exact c2314 h h3 h18 _x38 h15 h10 h19 h2
theorem c5335 (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x27 : ¬ p true 0 6) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c405 h _x23 _x22 _x30 _x41 _x42 t
  have h1 : ¬ p true 0 5 := fun t => c433 h t _x23 _x28 _x30 _x41 _x42
  exact c937 h _x24 _x25 h1 _x27 _x33 _x34 h0 _x36
theorem c5336 (_x40 : p true 4 5) (_x14 : p false 2 5) (_x22 : p true 0 1) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p true 2 6 := fun t => c281 h _x23 _x22 _x29 _x38 h1 t
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 0 6 := fun t => c311 h t _x23 h3 _x29 _x38 h1
  have h5 : ¬ p true 0 4 := fun t => c73 h t _x23 h3 _x29 _x38 _x40
  have h6 : ¬ p true 0 3 := fun t => c77 h t _x23 h3 _x30 _x40 _x38
  have h7 : ¬ p true 2 3 := fun t => c57 h _x23 _x22 _x30 _x40 _x38 t
  have h8 : ¬ p true 2 4 := fun t => c45 h _x23 _x22 _x29 _x38 _x40 t
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h11 : ¬ p true 4 6 := fun t => c5335 h t h8 h7 h6 h5 h2 _x22 _x30 h4 h1 h3 _x23
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c688 h _x5 h10 t h12 _x15 _x14
  have h14 : ¬ p false 3 6 := fun t => c728 h _x5 h9 h12 t _x12 _x14
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 0 5 := fun t => c71 h t _x23 h3 _x29 h15 _x40
  have h18 : ¬ p true 2 5 := fun t => c775 h _x30 h3 t h1 h16 h15
  exact c937 h h6 h5 h17 h4 h7 h8 h18 h2
theorem c5337 (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x40 : ¬ p true 4 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x27 : ¬ p true 0 6) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 1 6 := fun t => c321 h _x24 _x23 _x28 t _x42 _x38
  have h3 : ¬ p true 4 6 := fun t => c525 h _x24 _x22 _x30 t _x42 _x38
  have h4 : ¬ p true 1 5 := fun t => c5113 h _x24 _x5 h1 _x42 h0 t _x30 _x28 _x12 _x23 _x38
  exact c1905 h _x26 h4 _x35 _x40 _x27 h2 _x36 h3
theorem c5338 (_x14 : p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 0 1 := fun t => c5334 h t _x15 _x10 _x7 _x12 _x29 _x23 _x38
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c281 h _x23 h3 _x29 _x38 h1 t
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5331 h t _x15 _x10 _x7 _x12 _x29 _x23 _x38)
  have h6 : ¬ p false 1 4 := fun t => c5327 h t _x10 _x7 _x12 _x29 _x23 _x38
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 6 := fun t => c311 h t _x23 h8 _x29 _x38 h1
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p true 4 5 := fun t => c5336 h t _x14 h3 h5 _x15 h7 _x7 _x12 _x29 _x23 _x38
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c740 h h10 h5 h12 t _x12 _x15
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 0 5 := fun t => c75 h t _x23 h8 h7 h14 _x38
  have h16 : ¬ p true 2 5 := fun t => c53 h _x23 h3 h7 h14 _x38 t
  have h17 : ¬ p true 0 3 := fun t => c5337 h t h16 h15 h11 h4 h3 h5 h7 h9 h1 h8 _x12 _x23 _x38
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c678 h h5 h18 _x12 _x15 t h12
  have h20 : ¬ p false 1 6 := fun t => c358 h h10 h18 _x12 _x14 _x10 t
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p true 2 4 := fun t => c765 h _x29 h8 t h21 h1 _x38
  have h24 : ¬ p true 0 4 := fun t => c509 h t h3 _x29 _x38 h1 h21
  have h25 : ¬ p true 2 3 := fun t => c189 h _x23 h3 h22 h21 h14 t
  exact c5335 h h21 h23 h25 h17 h24 h4 h3 h7 h9 h1 h8 _x23
theorem c5339 (_x15 : p false 2 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c5327 h t _x10 _x7 _x12 _x29 _x23 _x38
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c311 h t _x23 h2 _x29 _x38 h4
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5331 h t _x15 _x10 _x7 _x12 _x29 _x23 _x38)
  have h8 : ¬ p false 1 3 := fun t => c372 h h6 h7 _x10 t _x12 _x15
  have h9 : ¬ p false 0 1 := fun t => c5334 h t _x15 _x10 _x7 _x12 _x29 _x23 _x38
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : ¬ p false 2 5 := fun t => c5338 h t _x15 _x10 _x7 _x12 _x29 _x23 _x38
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c103 h t _x23 h12 _x38 _x29 h1
  have h14 : ¬ p true 3 4 := fun t => c53 h _x23 h10 h1 t _x38 h12
  have h15 : ¬ p true 4 6 := fun t => c405 h _x23 h10 h1 t h4 h12
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h19 : ¬ p false 3 5 := fun t => c726 h h7 h16 h18 _x15 _x12 t
  have h20 : ¬ p false 4 5 := fun t => c740 h h6 h7 t h17 _x12 _x15
  exact c1332 h h9 _x7 h8 h0 h11 h19 h20 h3
theorem c5340 (_x19 : ¬ p false 4 5) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c1312 h _x7 _x8 _x9 t _x14 _x17 _x19 _x21)
  have h4 : ¬ p true 0 3 := fun t => c77 h t _x23 h1 h0 h2 _x38
  have h5 : ¬ p false 0 3 := fun t => c186 h t _x1 h3 _x20 _x13 _x12
  exact c3 h h5 h4
theorem c5341 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x10 : p false 1 5) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 3 4 := fun t => c787 h h0 h1 h3 h2 _x38 t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c406 h _x6 _x1 _x10 t _x13 _x20
  have h7 : ¬ p false 3 5 := fun t => c526 h _x6 _x1 _x10 t h5 _x20
  have h8 : ¬ p false 1 3 := fun t => c154 h _x6 _x1 t _x12 _x13 _x20
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c5340 h t h8 h7 h6 _x20 _x13 _x1 _x9 _x21 _x7 _x12 _x23 _x38)
  have h10 : ¬ p false 0 2 := fun t => c68 h t _x1 _x10 h9 h5 _x12
  have h11 : ¬ p false 0 3 := fun t => c66 h t _x1 _x10 h9 _x13 _x12
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c1424 h h10 _x7 h6 _x15 h11 h8 h7 t)
  exact c530 h _x6 _x1 _x10 h9 h5 h12
theorem c5342 (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c311 h t _x23 h0 _x29 _x38 h2
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c5327 h t _x10 _x7 _x12 _x29 _x23 _x38
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p false 2 6 := fun t => c5339 h t _x10 _x7 _x12 _x29 _x23 _x38
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 h2 h8
  have h10 : ¬ p true 2 4 := fun t => c817 h h6 _x29 _x38 h2 h8 t
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : ¬ p false 4 6 := fun t => c5341 h t h12 h11 h7 h5 _x10 h4 h1 _x7 _x12 _x23 _x38
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c785 h _x29 h0 h8 h14 t _x38
  have h16 : ¬ p true 0 3 := fun t => c225 h t _x23 h8 h14 h6 _x29
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  exact c66 h h18 h11 _x10 h17 h12 _x12
theorem c5343 (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x22 : ¬ p true 0 1) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x10 : ¬ p false 1 5) (_x27 : ¬ p true 0 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p true 0 4 := fun t => c437 h t _x23 h3 h2 h4 _x41
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 0 5 := fun t => c433 h t _x23 h3 h7 _x41 h4
  have h9 : ¬ p true 2 3 := fun t => c749 h h7 h3 t _x38 h4 _x41
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : ¬ p false 3 6 := fun t => c738 h h6 h10 _x19 h1 _x12 t
  have h12 : ¬ p true 0 3 := fun t => c5113 h t h10 h6 h4 _x19 h2 h7 h3 _x12 _x23 _x38
  have h13 : ¬ p false 1 3 := fun t => c34 h h10 h0 t _x12 h1 _x19
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c1362 h _x7 h13 _x9 _x10 t h11 _x20 _x21)
  have h16 : ¬ p true 2 5 := fun t => c769 h h7 h3 t _x38 h14 _x41
  have h17 : ¬ p false 3 4 := fun t => c740 h h6 h10 _x19 t _x12 h15
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c952 h _x22 h12 h5 _x27 h9 _x34 h16 t)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  exact c787 h h7 h3 h18 h4 _x38 h19
theorem c5344 (_x9 : p false 1 4) (_x19 : p false 4 5) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c765 h _x29 h1 t _x41 h3 _x38
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 0 6 := fun t => c311 h t _x23 h1 _x29 _x38 h3
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c166 h h9 h0 _x9 h5 _x12 t
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c313 h t _x23 h1 _x29 h11 h3
  have h13 : ¬ p true 0 3 := fun t => c317 h t _x23 h1 h7 h3 h11
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c54 h h14 h0 _x9 _x19 t _x12
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c769 h t h1 h16 _x38 h11 _x41
  have h18 : ¬ p true 4 5 := fun t => c773 h _x29 h1 h16 t _x41 h11
  have h19 : ¬ p true 3 4 := fun t => c777 h _x29 h1 h16 h3 _x41 t
  exact c1046 h _x22 h13 h12 h8 h17 h4 h19 h18
theorem c5345 (_x19 : p false 4 5) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c765 h _x29 h0 t _x41 h2 _x38
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c311 h t _x23 h0 _x29 _x38 h2
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c5344 h t _x19 _x22 _x41 _x7 _x12 _x29 _x23 _x38
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c5343 h h9 t _x19 _x22 h3 _x41 h5 h7 h1 _x7 _x12 _x23 _x38)
  have h12 : ¬ p true 0 5 := fun t => c433 h t _x23 h0 h10 _x41 h2
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c738 h h8 h13 _x19 h4 _x12 t
  have h15 : ¬ p true 0 3 := fun t => c5113 h t h13 h8 h2 _x19 h6 h10 h0 _x12 _x23 _x38
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h18 : ¬ p true 2 5 := fun t => c769 h h10 h0 t _x38 h16 _x41
  have h19 : ¬ p false 2 5 := fun t => c674 h h8 h17 _x12 t _x19 h11
  exact c14 h h19 h18
theorem c5348 (_x9 : p false 1 4) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x42 : p true 5 6) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c166 h _x6 _x1 _x9 _x13 _x12 t
  have h1 : ¬ p false 3 4 := fun t => c170 h _x6 _x1 _x9 t _x12 _x15
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c2332 h h3 _x38 _x42 _x41 _x40 h2
theorem c5349 (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 0 4 := fun t => c437 h t _x23 h2 h1 h4 _x41
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c765 h _x29 h2 t _x41 h4 _x38
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 0 6 := fun t => c311 h t _x23 h2 _x29 _x38 h4
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h12 : ¬ p false 4 5 := fun t => c5345 h t _x22 _x41 _x7 _x12 _x29 _x23 _x38
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c785 h _x29 h2 t _x41 h13 _x38
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c5348 h t h15 h13 h11 h8 _x41 h10 h4 _x12 _x38
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c433 h t _x23 h2 h17 _x41 h4
  have h19 : ¬ p true 2 3 := fun t => c749 h h17 h2 t _x38 h4 _x41
  have h20 : ¬ p true 0 3 := fun t => c77 h t _x23 h2 h17 h13 _x38
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c947 h _x22 h20 h18 h9 h19 h7 t h14)
  have h23 : ¬ p true 3 6 := fun t => c2167 h h19 h7 h18 h20 _x22 h9 _x29 h14 t h13 _x41
  have h24 : ¬ p true 3 4 := fun t => c777 h _x29 h2 h22 h4 _x41 t
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h24)
  have h27 : ¬ p false 3 5 := fun t => c712 h h21 h6 h8 h15 h25 t
  have h28 : ¬ p false 2 5 := fun t => c720 h h21 h6 h26 h25 h15 t
  have h29 : ¬ p false 1 6 := fun t => c182 h h6 h11 t h25 _x12 h8
  have h30 : ¬ p false 1 3 := fun t => c162 h h6 h11 t h25 h15 h8
  exact c1312 h _x7 h30 h16 h29 h28 h27 h12 h3
theorem c5350 (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c749 h _x30 _x28 t _x38 _x42 _x41
  have h1 : ¬ p true 0 3 := fun t => c525 h t _x22 _x30 _x41 _x42 _x38
  exact c5335 h _x41 _x34 h0 h1 _x25 _x36 _x22 _x30 _x27 _x42 _x28 _x23
theorem c5351 (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x28 : p true 1 2) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c439 h t _x23 _x28 _x32 _x41 _x40
  have h1 : ¬ p true 2 5 := fun t => c425 h _x23 _x22 _x32 _x41 _x40 t
  exact c937 h _x24 _x25 h0 _x27 _x33 _x34 h1 _x36
theorem c5352 (_x18 : p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c694 h _x6 _x3 t _x19 _x13 _x15
  have h1 : ¬ p false 1 6 := fun t => c238 h _x6 _x3 _x12 _x13 _x9 t
  have h2 : ¬ p false 0 1 := fun t => c166 h _x6 t _x9 _x13 _x12 _x18
  have h3 : ¬ p false 0 5 := fun t => c698 h t _x3 _x18 _x15 _x13 _x19
  have h4 : ¬ p false 2 5 := fun t => c722 h _x6 _x4 _x19 t _x12 _x18
  exact c5326 h h1 h4 h0 h2 h3 _x15 _x13 _x9 _x6 _x21 _x7 _x23 _x38
theorem c5353 (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c311 h t _x23 h0 _x29 _x38 h2
  have h4 : ¬ p true 2 4 := fun t => c765 h _x29 h0 t _x41 h2 _x38
  have h5 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p true 0 4 := fun t => c437 h t _x23 h0 h6 h2 _x41
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c5349 h t _x41 _x7 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 2 6 := fun t => c281 h _x23 h8 _x29 _x38 h2 t
  have h10 : ¬ p true 1 4 := fun t => c5350 h t h9 h8 h7 h4 _x41 h3 h2 h0 _x23 _x38
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h17 : ¬ p false 1 6 := fun t => c238 h h15 h16 _x12 h14 h11 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c309 h _x23 h8 h18 h2 _x38 t
  have h20 : ¬ p true 4 5 := fun t => c5351 h t h19 h18 _x24 h9 h8 h7 h4 _x41 h3 h0 _x23
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c5352 h t h21 h16 h11 h12 h13 h14 h15 h1 _x7 _x12 _x23 _x38
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p true 0 5 := fun t => c313 h t _x23 h0 _x29 h23 h2
  have h25 : ¬ p true 2 5 := fun t => c285 h _x23 h8 _x29 h23 h2 t
  exact c937 h _x24 h7 h24 h3 h19 h4 h25 h9
theorem c5354 (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c311 h t _x23 h2 _x29 _x38 h4
  have h6 : ¬ p true 2 4 := fun t => c765 h _x29 h2 t _x41 h4 _x38
  have h7 : ¬ p true 0 4 := fun t => c437 h t _x23 h2 h1 h4 _x41
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c5349 h t _x41 _x7 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 2 6 := fun t => c281 h _x23 h8 _x29 _x38 h4 t
  have h10 : ¬ p true 1 4 := fun t => c5350 h t h9 h8 h7 h6 _x41 h5 h4 h2 _x23 _x38
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c5353 h t _x41 _x7 _x12 _x29 _x23 _x38)
  have h12 : ¬ p true 1 6 := fun t => c321 h h11 _x23 h2 t h4 _x38
  have h13 : ¬ p true 3 6 := fun t => c317 h h11 _x23 h2 h1 h4 t
  have h14 : ¬ p true 3 4 := fun t => c537 h h11 h8 h1 h4 _x41 t
  exact c5202 h h13 h7 h12 h11 h9 h1 h5 h14 h10 _x29 _x23
theorem c5355 (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c5202 h _x39 _x25 _x32 _x24 _x36 _x31 _x27 t _x30 _x29 _x23)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c1856 h _x25 _x30 _x34 t _x27 _x32 _x36 _x39)
  exact c81 h _x24 _x23 _x28 _x31 h1 h0
theorem c5356 (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 6 := fun t => c317 h _x24 _x23 h4 h1 h3 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 1 6 := fun t => c321 h _x24 _x23 h4 t h3 _x38
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p true 0 6 := fun t => c311 h t _x23 h4 _x29 _x38 h3
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : ¬ p false 0 1 := fun t => c182 h h12 t h8 h6 _x12 h9
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c5355 h t _x25 h5 h7 _x24 _x36 _x34 h1 h10 h4 _x29 _x23)
  have h16 : ¬ p true 4 5 := fun t => c77 h _x24 _x23 h4 h15 t _x38
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c1846 h _x25 _x34 t h16 h10 h7 _x36 h5)
  have h19 : ¬ p false 2 5 := fun t => c722 h h11 h12 h17 t _x12 h6
  have h20 : ¬ p true 2 5 := fun t => c53 h _x23 h14 h15 h18 _x38 t
  exact c14 h h19 h20
theorem c5357 (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 4 6 := fun t => c5354 h t _x7 _x12 _x29 _x23 _x38
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c311 h t _x23 h6 _x29 _x38 h8
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p true 1 6 := fun t => c321 h _x24 _x23 h6 t h8 _x38
  have h12 : ¬ p true 3 6 := fun t => c317 h _x24 _x23 h6 h5 h8 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c5356 h t _x24 _x36 _x34 _x7 _x12 _x29 _x23 _x38)
  have h16 : ¬ p true 4 5 := fun t => c73 h h15 _x23 h6 _x29 _x38 t
  have h17 : ¬ p true 3 4 := fun t => c79 h h15 _x23 h6 h5 _x38 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c1841 h t _x34 h17 h16 h9 h11 _x36 h12)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h21 : ¬ p false 0 5 := fun t => c738 h h10 t h18 h1 _x12 h14
  have h22 : ¬ p true 2 5 := fun t => c103 h h15 _x23 t _x38 _x29 h19
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h24 : ¬ p false 1 3 := fun t => c806 h h13 t h20 h18 h23 h0
  have h25 : ¬ p false 1 4 := fun t => c842 h h13 t h18 h23 _x12 h14
  have h26 : ¬ p false 0 2 := fun t => c650 h h10 t h23 h18 h20 h14
  have h27 : ¬ p false 0 4 := fun t => c722 h h10 t h18 h23 _x12 h14
  have h28 : ¬ p false 0 3 := fun t => c674 h h10 t _x12 h23 h18 h3
  exact c886 h h26 h28 h27 h21 _x7 h24 h25 h4
theorem c5358 (_x25 : p true 0 4) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c5354 h t _x7 _x12 _x29 _x23 _x38
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c311 h t _x23 h2 _x29 _x38 h4
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 h2 _x29 _x38 t
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c678 h t _x3 _x12 _x15 h1 h8
  have h10 : ¬ p false 3 5 := fun t => c694 h h6 _x3 t h8 _x13 _x15
  have h11 : ¬ p false 2 5 := fun t => c674 h h6 _x3 _x12 t h8 h1
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : ¬ p true 3 6 := fun t => c313 h h12 _x23 h2 _x29 t h4
  have h15 : ¬ p true 1 4 := fun t => c103 h _x25 _x23 h13 _x38 _x29 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : ¬ p false 0 1 := fun t => c168 h _x3 t h17 _x13 _x15 h16
  have h19 : ¬ p false 1 6 := fun t => c238 h h6 _x3 _x12 _x13 h17 t
  exact c5326 h h19 h11 h10 h18 h9 _x15 _x13 h17 h6 h3 _x7 _x23 _x38
theorem c5359 (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1327 h _x1 _x7 _x8 _x11 _x14 t _x19 _x21)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c1329 h _x1 _x7 _x8 _x11 t _x14 _x19 _x21)
  exact c726 h h1 _x4 _x20 _x15 _x12 h0
theorem c5360 (_x9 : p false 1 4) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c238 h _x6 _x3 _x12 _x13 _x9 t
  have h1 : ¬ p false 0 1 := fun t => c166 h _x6 t _x9 _x13 _x12 _x18
  have h2 : ¬ p false 4 5 := fun t => c5352 h _x18 t _x3 _x9 _x15 _x4 _x13 _x6 _x21 _x7 _x12 _x23 _x38
  have h3 : ¬ p false 1 3 := fun t => c230 h _x6 _x3 t _x9 _x13 _x15
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c5359 h t h3 h2 h1 h0 _x4 _x15 _x20 _x21 _x7 _x12)
  have h5 : ¬ p false 3 5 := fun t => c690 h _x6 _x3 t h4 _x13 _x20
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c1328 h h1 _x7 h3 h0 t h5 h2 _x21)
  exact c702 h h6 _x3 _x18 _x20 _x13 h4
theorem c5361 (_x14 : p false 2 5) (_x11 : ¬ p false 1 6) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c702 h t _x3 _x18 _x20 _x13 _x14
  have h1 : ¬ p false 3 5 := fun t => c690 h _x6 _x3 t _x14 _x13 _x20
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c1313 h _x7 t _x9 _x11 h0 h1 _x19 _x21)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1323 h t _x7 _x9 _x11 h0 h1 _x19 _x21)
  exact c156 h _x4 h3 h2 _x12 _x15 _x20
theorem c5362 (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1314 h _x7 t _x9 _x11 _x5 _x14 _x19 _x21)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1324 h t _x7 _x9 _x11 _x5 _x14 _x19 _x21)
  exact c156 h _x4 h1 h0 _x12 _x15 _x20
theorem c5363 (_x11 : ¬ p false 1 6) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c5361 h t _x11 _x19 _x9 _x18 _x4 _x3 _x15 _x13 _x20 _x6 _x21 _x7 _x12
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5362 h t h0 _x11 _x19 _x9 _x4 _x15 _x20 _x21 _x7 _x12)
  have h2 : ¬ p false 3 5 := fun t => c734 h _x6 h1 t _x12 _x13 _x20
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1322 h t _x7 _x9 _x11 h0 h2 _x19 _x21)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c1312 h _x7 t _x9 _x11 h0 h2 _x19 _x21)
  exact c154 h _x6 h3 h4 _x12 _x13 _x20
theorem c5364 (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c1334 h _x1 _x7 _x8 _x9 t _x14 _x19 _x21)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1332 h _x1 _x7 _x8 _x9 _x14 t _x19 _x21)
  exact c734 h _x6 h0 h1 _x12 _x13 _x20
theorem c5365 (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c5363 h t _x19 _x12 _x9 _x18 _x4 _x3 _x15 _x13 _x20 _x6 _x21 _x7)
  have h1 : ¬ p false 0 1 := fun t => c186 h _x3 t h0 _x20 _x13 _x12
  have h2 : ¬ p false 1 3 := fun t => c232 h _x4 _x3 t h0 _x15 _x13
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c5364 h t h2 h1 _x19 _x9 _x13 _x20 _x6 _x21 _x7 _x12)
  have h4 : ¬ p false 0 5 := fun t => c702 h t _x3 _x18 _x20 _x13 h3
  have h5 : ¬ p false 3 5 := fun t => c690 h _x6 _x3 t h3 _x13 _x20
  exact c1333 h h1 _x7 h2 _x9 h4 h5 _x19 _x21
theorem c5366 (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c186 h _x3 t _x11 _x20 _x13 _x12
  have h1 : ¬ p false 1 3 := fun t => c232 h _x4 _x3 t _x11 _x15 _x13
  exact c1335 h h0 _x7 h1 _x9 _x5 _x14 _x17 _x21
theorem c5367 (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x7 : ¬ p false 1 2) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c5365 h t _x9 _x12 _x7 _x18 _x4 _x3 _x15 _x13 _x20 _x6 _x21)
  have h1 : ¬ p false 0 5 := fun t => c678 h t _x3 _x12 _x15 _x20 h0
  have h2 : ¬ p false 3 5 := fun t => c694 h _x6 _x3 t h0 _x13 _x15
  have h3 : ¬ p false 2 5 := fun t => c674 h _x6 _x3 _x12 t h0 _x20
  have h4 : ¬ p false 1 6 := fun t => c5366 h t h3 h2 h1 _x9 _x4 _x3 _x15 _x13 _x20 _x21 _x7 _x12
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1325 h t _x7 _x9 h4 h1 h3 h2 _x21)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c1315 h _x7 t _x9 h4 h1 h3 h2 _x21)
  exact c154 h _x6 h5 h6 _x12 _x13 _x20
theorem c5368 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x38 : p true 3 5) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c5360 h t _x18 _x4 _x3 _x15 _x13 _x20 _x6 _x21 _x7 _x12 _x23 _x38
  exact c5367 h h0 _x18 _x12 _x7 _x21 _x4 _x3 _x15 _x13 _x20 _x6
theorem c5369 (_x9 : ¬ p false 1 4) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c5354 h t _x7 _x12 _x29 _x23 _x38
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 0 3 := fun t => c5357 h t _x36 _x34 _x7 _x12 _x29 _x23 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 0 6 := fun t => c311 h t _x23 h7 _x29 _x38 h6
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : ¬ p true 0 4 := fun t => c5358 h t h4 h2 h10 _x7 _x12 _x29 _x23 _x38
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c5368 h t h12 _x38 h4 h2 h10 h1 h9 h5 _x7 _x12 _x23
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 0 5 := fun t => c313 h t _x23 h7 _x29 h14 h6
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 4 5 := fun t => c678 h h16 h4 _x12 h2 h1 t
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : ¬ p false 3 5 := fun t => c734 h h9 h16 t _x12 h10 h1
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h21 : ¬ p true 2 3 := fun t => c753 h h20 h7 t h14 h6 h18
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c937 h h3 h11 h15 h8 h21 _x34 t _x36)
  have h23 : ¬ p true 0 1 := fun t => c285 h _x23 t _x29 h14 h6 h22
  have h24 : ¬ p true 3 4 := fun t => c775 h h20 h7 h22 h6 h14 t
  have h25 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h23)
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h24)
  have h27 : ¬ p false 1 3 := fun t => c154 h h9 h25 t _x12 h10 h1
  have h28 : ¬ p false 2 5 := fun t => c688 h h16 h4 h26 h1 h2 t
  exact c5340 h h17 h27 h19 h28 h1 h10 h25 _x9 h5 _x7 _x12 _x23 _x38
theorem c5370 (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 4 6 := fun t => c5354 h t _x7 _x12 _x29 _x23 _x38
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c311 h t _x23 h3 _x29 _x38 h5
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p true 0 3 := fun t => c5357 h t _x36 _x34 _x7 _x12 _x29 _x23 _x38
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p true 0 4 := fun t => c5358 h t h10 h8 h0 _x7 _x12 _x29 _x23 _x38
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c5368 h t h12 _x38 h10 h8 h0 h2 h7 h4 _x7 _x12 _x23
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 0 5 := fun t => c313 h t _x23 h3 _x29 h14 h5
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c5369 h t _x36 _x34 _x7 _x12 _x29 _x23 _x38)
  have h17 : ¬ p false 1 6 := fun t => c238 h h7 h10 _x12 h0 h16 t
  have h18 : ¬ p false 0 1 := fun t => c174 h h10 t h16 h2 h8 _x12
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h21 : ¬ p true 2 5 := fun t => c305 h _x23 h20 h19 h14 _x38 t
  have h22 : ¬ p true 2 3 := fun t => c309 h _x23 h20 h19 h5 _x38 t
  exact c937 h h9 h11 h15 h6 h22 _x34 h21 _x36
theorem c5372 (_x40 : p true 4 5) (_x39 : p true 3 6) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x27 : ¬ p true 0 6) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c781 h t _x28 _x36 _x39 _x38 _x40
  have h1 : ¬ p true 3 4 := fun t => c789 h _x29 _x28 _x36 _x42 _x40 t
  exact c1045 h _x22 _x24 _x26 _x27 h0 _x34 h1 _x41
theorem c5373 (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x27 : ¬ p true 0 6) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c1044 h _x22 _x24 _x26 _x27 t _x34 _x40 _x41)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1042 h _x22 _x24 _x26 _x27 _x34 t _x40 _x41)
  exact c787 h h0 _x28 _x36 _x42 _x38 h1
theorem c5374 (_x34 : ¬ p true 2 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c5354 h t _x7 _x12 _x29 _x23 _x38
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c311 h t _x23 h4 _x29 _x38 h6
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c5370 h t _x34 _x7 _x12 _x29 _x23 _x38)
  have h11 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 h6 h10
  have h12 : ¬ p true 0 3 := fun t => c345 h t _x23 h10 h6 h3 _x29
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : ¬ p false 1 3 := fun t => c154 h h8 h13 t _x12 h9 h1
  have h16 : ¬ p false 1 6 := fun t => c186 h h14 h13 t h1 h9 _x12
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c339 h t _x23 h10 h17 _x29 _x38
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 3 5 := fun t => c734 h h8 h19 t _x12 h9 h1
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c5373 h t h18 h12 h11 h10 _x34 h0 h7 h6 h4 _x38)
  have h22 : ¬ p true 3 4 := fun t => c789 h _x29 h4 h10 h6 h21 t
  have h23 : ¬ p true 3 6 := fun t => c5372 h h21 t h18 h12 h11 h10 _x34 h0 h7 h6 h4 _x29 _x38
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h26 : ¬ p false 2 5 := fun t => c730 h h8 h19 t _x12 h24 h1
  exact c3574 h h25 h20 h26 h5 h15 _x12 h16 h9 _x7 h8 h19 h13
theorem c5375 (_x36 : p true 2 6) (_x4 : p false 0 4) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p true 1 4 := fun t => c817 h t _x29 _x38 h1 _x36 _x34
  have h3 : ¬ p true 1 6 := fun t => c815 h t _x29 _x38 _x40 _x34 _x36
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : ¬ p false 2 4 := fun t => c166 h _x6 _x1 h4 t _x12 _x18
  have h7 : ¬ p false 2 6 := fun t => c174 h _x3 _x1 h4 _x20 t _x12
  have h8 : ¬ p false 3 5 := fun t => c592 h _x5 _x4 h4 h5 _x18 t
  have h9 : ¬ p false 4 5 := fun t => c578 h _x5 _x3 _x18 h5 h4 t
  exact c1522 h h0 _x7 h6 h7 _x10 h8 h9 _x21
theorem c5376 (_x40 : p true 4 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c5374 h t _x7 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 4 6 := fun t => c5354 h t _x7 _x12 _x29 _x23 _x38
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c311 h t _x23 h4 _x29 _x38 h6
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c73 h t _x23 h4 _x29 _x38 _x40
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c4881 h h10 _x3 _x1 t
  have h12 : ¬ p true 2 6 := fun t => c5375 h t h10 _x40 _x1 _x5 _x18 _x3 h0 h2 h3 h8 h5 _x7 _x12 _x29 _x38
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c174 h _x3 _x1 t h2 h13 _x12
  have h15 : ¬ p false 2 4 := fun t => c5368 h _x18 h10 _x38 _x3 h13 t h2 h8 h5 _x7 _x12 _x23
  exact c5070 h h5 _x7 h14 _x29 _x12 h11 _x38 h15
theorem c5377 (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x18 : p false 3 6) (_x24 : ¬ p true 0 3) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c5374 h t _x7 _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 4 6 := fun t => c5354 h t _x7 _x12 _x29 _x23 _x38
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c311 h t _x23 h7 _x29 _x38 h9
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h12 : ¬ p true 4 5 := fun t => c5376 h t h11 h0 _x18 h1 _x7 _x12 _x29 _x23 _x38
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c678 h h0 h1 _x12 t h4 h13
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c817 h t _x29 _x38 h9 h15 h2
  have h17 : ¬ p true 3 4 := fun t => c805 h h6 _x29 t h2 h15 h9
  exact c1043 h _x22 _x24 _x26 h10 h16 h17 h12 h3
theorem c5378 (_x26 : ¬ p true 0 5) (_x18 : p false 3 6) (_x24 : ¬ p true 0 3) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c5374 h t _x7 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 4 6 := fun t => c5354 h t _x7 _x12 _x29 _x23 _x38
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c5377 h t _x26 _x18 _x24 _x7 _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 2 6 := fun t => c281 h _x23 h7 _x29 _x38 h5 t
  have h9 : ¬ p true 4 5 := fun t => c45 h _x23 h7 _x29 _x38 t h1
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  exact c678 h h6 h0 _x12 h10 h3 h11
theorem c5379 (_x22 : p true 0 1) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c5374 h t _x7 _x12 _x29 _x23 _x38)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 0 4 := fun t => c135 h _x26 t h0 h1 _x29 _x38
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c95 h _x26 _x23 h0 t _x29 h5
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c91 h _x26 _x23 h0 t _x29 _x38
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p true 4 6 := fun t => c5354 h t _x7 _x12 _x29 _x23 _x38
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 6 := fun t => c311 h t _x23 h1 _x29 _x38 h13
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h16 : ¬ p true 2 6 := fun t => c281 h _x23 _x22 _x29 _x38 h13 t
  have h17 : ¬ p true 4 5 := fun t => c45 h _x23 _x22 _x29 _x38 t h0
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h20 : ¬ p false 0 1 := fun t => c170 h h15 t h9 h7 _x12 h18
  have h21 : ¬ p false 0 5 := fun t => c5056 h h7 t _x29 h9 h15 _x12 _x23 _x38 h18 h0
  have h22 : ¬ p false 1 6 := fun t => c240 h h3 _x3 _x12 h18 t h9
  have h23 : ¬ p false 1 3 := fun t => c252 h h15 h3 h9 t _x12 h18
  have h24 : ¬ p false 2 5 := fun t => c674 h h15 _x3 _x12 t h19 h11
  have h25 : ¬ p false 3 5 := fun t => c724 h h15 h3 h19 t _x12 h18
  exact c1330 h h20 _x7 h23 h22 h21 h24 h25 h12
theorem c5380 (_x19 : p false 4 5) (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 5 := fun t => c578 h t _x3 _x18 _x11 _x9 _x19
  have h1 : ¬ p false 3 5 := fun t => c518 h _x6 _x1 _x9 _x19 t _x18
  exact c1525 h _x2 _x7 _x13 _x15 h0 _x10 h1 _x21
theorem c5381 (_x18 : p false 3 6) (_x24 : ¬ p true 0 3) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c5374 h t _x7 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 4 6 := fun t => c5354 h t _x7 _x12 _x29 _x23 _x38
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 0 6 := fun t => c311 h t _x23 h5 _x29 _x38 h7
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5378 h t _x18 _x24 _x7 _x12 _x29 _x23 _x38)
  have h11 : ¬ p true 1 4 := fun t => c91 h h10 _x23 h1 t _x29 _x38
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p true 0 1 := fun t => c5379 h t h10 h0 _x7 _x12 _x29 _x23 _x38
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c174 h h0 h14 h12 h3 t _x12
  have h16 : ¬ p false 2 4 := fun t => c166 h h9 h14 h12 t _x12 _x18
  have h17 : ¬ p false 0 2 := fun t => c176 h t h14 h12 h3 _x18 _x12
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h19 : ¬ p true 1 6 := fun t => c339 h h10 _x23 h18 t _x29 _x38
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c5380 h t h20 h17 h16 h15 h14 h12 _x18 h0 h4 h9 h6 _x7
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c1524 h h17 _x7 h16 h15 t h4 h21 h6)
  exact c5376 h h22 h14 h23 _x18 h0 _x7 _x12 _x29 _x23 _x38
theorem c5382 (_x24 : ¬ p true 0 3) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c5374 h t _x7 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 4 6 := fun t => c5354 h t _x7 _x12 _x29 _x23 _x38
  have h2 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c311 h t _x23 h4 _x29 _x38 h6
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c5381 h t _x24 _x7 _x12 _x29 _x23 _x38
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c313 h t _x23 h4 _x29 h10 h6
  have h12 : ¬ p true 1 4 := fun t => c5067 h h10 h7 h6 h4 h11 t _x29 _x12 _x38 h0
  have h13 : ¬ p true 4 5 := fun t => c761 h _x29 h4 h0 t h6 h10
  have h14 : ¬ p true 3 4 := fun t => c757 h h3 h4 h0 t h10 h6
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1043 h t _x24 h11 h7 h12 h14 h13 h1)
  have h19 : ¬ p false 2 6 := fun t => c5056 h h17 h15 _x29 h16 h8 _x12 _x23 _x38 t h0
  have h20 : ¬ p true 2 6 := fun t => c281 h _x23 h18 _x29 _x38 h6 t
  exact c15 h h19 h20
theorem c5383 (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 5 6 := fun t => c5311 h t _x7 _x12 _x29 _x23 _x38
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c311 h t _x23 h0 _x29 _x38 h2
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c5342 h t _x7 _x12 _x29 _x23 _x38
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c5354 h t _x7 _x12 _x29 _x23 _x38
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c5374 h t _x7 _x12 _x29 _x23 _x38)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c5382 h t _x7 _x12 _x29 _x23 _x38)
  have h11 : ¬ p true 1 6 := fun t => c321 h h10 _x23 h0 t h2 _x38
  have h12 : ¬ p true 2 6 := fun t => c345 h h10 _x23 t h2 h6 _x29
  have h13 : ¬ p true 4 5 := fun t => c97 h h10 _x23 h9 t h6 _x29
  have h14 : ¬ p true 0 4 := fun t => c127 h t h10 _x38 h6 h0 h9
  have h15 : ¬ p true 1 4 := fun t => c93 h h10 _x23 h9 t h6 _x38
  have h16 : ¬ p true 3 6 := fun t => c317 h h10 _x23 h0 h6 h2 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c1851 h h14 h15 t h13 h3 h11 h12 h16)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h24 : ¬ p false 0 2 := fun t => c208 h h21 t _x12 h23 h17 h22
  have h25 : ¬ p false 1 3 := fun t => c252 h h4 h21 h22 t _x12 h18
  have h26 : ¬ p true 0 5 := fun t => c125 h t h10 h19 h9 h0 h6
  have h27 : ¬ p true 0 1 := fun t => c65 h _x23 t h6 _x38 h19 h9
  have h28 : ¬ p false 3 4 := fun t => c5231 h h6 h23 h10 h17 t h9 h19 _x29 _x23 _x38
  have h29 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h26)
  have h30 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h27)
  have h31 : p false 2 4 := Classical.byContradiction (fun t => c5060 h h8 h30 _x7 h28 h29 h25 h22 h21 _x12 h24 h18 t)
  exact c418 h h29 h30 h17 h18 h31 h20
theorem c5384 (_x15 : p false 2 6) (_x5 : p false 0 5) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c264 h _x5 _x1 _x7 _x12 _x18 t
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 3 4 := fun t => c22 h _x5 _x1 _x7 _x12 t _x19
  have h3 : ¬ p false 4 6 := fun t => c390 h _x5 _x1 _x7 _x15 t _x19
  have h4 : ¬ p false 3 5 := fun t => c270 h _x5 _x1 _x7 _x15 _x18 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h6 : ¬ p true 2 4 := fun t => c645 h _x24 _x23 t h5 h1 _x38
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c738 h t _x5 _x19 h7 _x12 _x18
  have h9 : ¬ p false 1 3 := fun t => c34 h _x5 _x1 t _x12 h7 _x19
  have h10 : ¬ p false 1 6 := fun t => c418 h _x5 _x1 t _x15 h7 _x19
  have h11 : ¬ p false 0 3 := fun t => c698 h _x5 t _x18 _x15 h7 _x19
  exact c1724 h h11 h9 h2 h4 h8 h10 h3 h0
theorem c5385 (_x5 : p false 0 5) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p false 5 6 := fun t => c264 h _x5 _x1 h0 _x12 _x18 t
  have h2 : ¬ p false 3 4 := fun t => c22 h _x5 _x1 h0 _x12 t _x19
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h5 : ¬ p false 2 6 := fun t => c5384 h t _x5 _x18 _x19 _x1 _x24 h0 _x12 _x23 _x38
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 1 5 := fun t => c345 h _x24 _x23 h6 h3 t _x29
  have h8 : ¬ p true 0 4 := fun t => c667 h t _x23 h6 h3 _x38 h4
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h11 : ¬ p false 0 3 := fun t => c116 h h10 t _x12 h0 h9 _x19
  have h12 : ¬ p false 0 6 := fun t => c370 h t _x5 h9 h0 _x12 _x18
  have h13 : ¬ p false 4 6 := fun t => c750 h h9 h0 _x12 _x18 t _x19
  have h14 : ¬ p false 3 5 := fun t => c24 h h10 _x1 h0 _x12 t _x19
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c1723 h h11 t h2 h14 h12 h5 h13 h1)
  have h17 : ¬ p true 2 4 := fun t => c635 h h15 _x23 t h4 _x38 h3
  have h18 : ¬ p false 2 4 := fun t => c136 h _x5 h10 t _x12 h16 h9
  exact c13 h h18 h17
end A5.SevenCert
