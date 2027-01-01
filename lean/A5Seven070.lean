import A5Seven069
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c15252 (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p false 0 2 := fun t => c15234 h t _x27 _x29 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 3 5 := fun t => c77 h h1 h3 h5 h4 h6 t
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c431 h _x27 h3 h5 h4 h6 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 1 5 := fun t => c15250 h t _x27 _x29 _x7
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c15249 h t _x27 _x29 _x7)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h15 : ¬ p true 3 6 := fun t => c195 h _x27 h3 h5 h4 h14 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p true 2 6 := fun t => c243 h _x27 h1 h14 h4 h5 t
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h20 : ¬ p false 0 4 := fun t => c162 h t h13 h19 h16 h18 _x13
  have h21 : ¬ p false 3 4 := fun t => c804 h h12 h19 t _x13 h18 h10
  have h22 : ¬ p false 1 4 := fun t => c816 h t h19 h8 h10 h18 _x13
  have h23 : ¬ p false 0 5 := fun t => c15251 h t h22 h21 h20 h10 _x19 h13 h16 h2 h18 h19 _x7
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h25 : ¬ p true 2 5 := fun t => c123 h h24 h1 h14 h4 h5 t
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h25)
  have h27 : ¬ p false 0 6 := fun t => c278 h t h13 h19 h8 h26 h18
  have h28 : ¬ p false 4 6 := fun t => c822 h h12 h19 h16 t _x13 h26
  exact c1013 h h2 h0 h23 h27 h22 h21 _x19 h28
theorem c15253 (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p false 0 2 := fun t => c15234 h t _x27 _x29 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 3 5 := fun t => c77 h h1 h3 h5 h4 h6 t
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c431 h _x27 h3 h5 h4 h6 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 1 5 := fun t => c15250 h t _x27 _x29 _x7
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c15249 h t _x27 _x29 _x7)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h15 : ¬ p true 3 6 := fun t => c195 h _x27 h3 h5 h4 h14 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p true 2 6 := fun t => c243 h _x27 h1 h14 h4 h5 t
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h20 : ¬ p false 2 3 := fun t => c276 h _x5 h13 h19 t h18 h10
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 4 6 := fun t => c235 h _x27 h1 h21 h5 h4 t
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h24 : ¬ p false 3 4 := fun t => c504 h _x5 h13 h19 t h23 h10
  have h25 : ¬ p false 0 4 := fun t => c528 h t h13 h12 h8 h16 h23
  have h26 : ¬ p false 1 4 := fun t => c522 h _x5 h13 t h23 h16 h8
  exact c15251 h _x5 h26 h24 h25 h10 _x19 h13 h16 h2 h18 h19 _x7
theorem c15254 (_x19 : ¬ p false 4 5) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c15250 h t _x27 _x29 _x7
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15249 h t _x27 _x29 _x7)
  have h3 : ¬ p false 0 2 := fun t => c15234 h t _x27 _x29 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c243 h _x27 h9 h7 h6 h5 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p true 3 5 := fun t => c77 h h9 h4 h5 h6 h13 t
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c15252 h t _x19 _x27 _x29 _x7
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c245 h _x27 h9 h7 h17 h5 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 0 5 := fun t => c15253 h t _x19 _x27 _x29 _x7
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h22 : ¬ p true 2 5 := fun t => c123 h h21 h9 h7 h6 h5 t
  have h23 : ¬ p true 2 3 := fun t => c115 h h21 h9 t h5 h6 h13
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h26 : ¬ p false 0 6 := fun t => c278 h t h2 h12 h15 h24 h11
  have h27 : ¬ p false 3 4 := fun t => c13804 h h24 h3 h15 h8 _x19 h16 h2 h1 h20 h19 h11 t h12
  have h28 : p false 4 6 := Classical.byContradiction (fun t => c1012 h h3 h8 h20 h26 h16 h27 _x19 t)
  have h29 : p false 1 4 := Classical.byContradiction (fun t => c1016 h h3 h8 h20 h26 t h16 h27 _x19)
  exact c846 h h1 h29 h28 h11 h25 h15
theorem c15255 (_x35 : p true 2 5) (_x34 : p true 2 4) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 _x28 t
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c683 h _x27 _x24 _x37 _x34 _x35 t
  have h3 : ¬ p true 0 5 := fun t => c123 h t _x24 _x37 _x30 _x28 _x35
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h6 : ¬ p false 2 3 := fun t => c276 h h5 _x1 _x8 t h1 h4
  have h7 : ¬ p false 4 6 := fun t => c510 h h5 _x1 _x8 _x18 t _x19
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  exact c235 h _x27 _x24 h8 _x28 _x30 h9
theorem c15256 (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 0 3 := fun t => c15187 h t _x27 _x29 _x7
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c243 h _x27 h5 h1 h0 h3 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c15234 h t _x27 _x29 _x7
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c195 h _x27 h9 h3 h0 h1 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c15249 h t _x27 _x29 _x7)
  have h13 : ¬ p true 1 5 := fun t => c15250 h t _x27 _x29 _x7
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c15254 h t _x27 _x29 _x7)
  have h16 : ¬ p false 2 4 := fun t => c818 h h14 h2 h11 h7 t h15
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c245 h _x27 h5 h1 h17 h3 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p true 2 5 := fun t => c15255 h t h17 h15 h12 h11 h5 _x27 h0 h1 h2 h3
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 0 5 := fun t => c282 h t h12 h2 h11 h7 h21
  have h23 : ¬ p false 1 4 := fun t => c820 h t h2 h11 h7 h21 h15
  have h24 : ¬ p false 3 4 := fun t => c806 h h19 h2 t h15 h21 h7
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h26 : ¬ p true 3 5 := fun t => c75 h h25 h9 h3 h0 h1 t
  have h27 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h26)
  have h28 : ¬ p false 0 6 := fun t => c278 h t h12 h2 h27 h21 h7
  have h29 : p false 4 6 := Classical.byContradiction (fun t => c1015 h h8 h4 h22 h28 h23 h16 h24 t)
  have h30 : ¬ p false 2 3 := fun t => c798 h h14 h2 t h7 h29 h15
  have h31 : p true 2 3 := Classical.byContradiction (fun t => c12 h h30 t)
  have h32 : ¬ p true 4 6 := fun t => c235 h _x27 h5 h31 h3 h0 t
  have h33 : ¬ p true 4 5 := fun t => c115 h h25 h5 h31 h3 h0 t
  exact c1887 h h13 h20 h26 h33 h18 h6 h10 h32
theorem c15257 (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c33 h _x24 _x22 _x28 t _x40 _x37
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 4 6 := fun t => c153 h _x24 _x22 _x28 _x36 t _x37
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 1 6 := fun t => c216 h _x3 _x2 h4 _x20 t _x8
  have h6 : ¬ p false 3 5 := fun t => c690 h h3 _x3 t h1 h4 _x20
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h9 : ¬ p true 0 2 := fun t => c221 h _x24 t _x36 h7 _x30 _x37
  have h10 : ¬ p true 5 6 := fun t => c549 h _x24 _x22 h7 t _x40 _x37
  have h11 : ¬ p true 2 3 := fun t => c845 h h7 _x30 _x40 h8 t _x36
  have h12 : ¬ p true 3 6 := fun t => c781 h _x30 _x28 _x36 t h8 _x40
  exact c1593 h h9 h11 _x34 h0 _x27 h12 h2 h10
theorem c15258 (_x34 : p true 2 4) (_x2 : p false 0 2) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x6 : p false 0 6) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c33 h _x24 _x22 _x28 t _x40 _x37
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t _x36 _x34 _x37
  have h3 : ¬ p true 3 5 := fun t => c29 h _x24 _x22 _x28 _x34 _x40 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  exact c334 h _x6 _x2 h1 h5 _x8 h4
theorem c15259 (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c779 h _x31 _x28 _x36 t _x37 _x40
  have h1 : ¬ p true 2 3 := fun t => c861 h _x32 _x31 _x40 _x37 t _x36
  exact c1593 h _x23 h1 _x34 _x35 _x27 h0 _x41 _x42
theorem c15260 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h8 : ¬ p true 2 4 := fun t => c15258 h t _x2 h6 _x40 _x24 _x36 h7 h2 h1 h0
  have h9 : ¬ p false 0 3 := fun t => c15257 h h8 t _x2 h6 _x40 _x24 _x36 h5 h4 h3 h2 h1 h0
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : ¬ p true 2 5 := fun t => c33 h _x24 h6 h0 t _x40 h2
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p true 4 6 := fun t => c153 h _x24 h6 h0 _x36 t h2
  have h14 : ¬ p false 1 6 := fun t => c810 h t h1 _x17 h12 h10 h5
  have h15 : ¬ p false 3 4 := fun t => c646 h h7 _x2 h12 _x17 t h5
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : ¬ p true 0 2 := fun t => c221 h _x24 t _x36 h16 h3 h2
  have h18 : ¬ p true 5 6 := fun t => c549 h _x24 h6 h16 t _x40 h2
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p true 1 5 := fun t => c15259 h t h18 h17 h16 h8 h13 h11 _x40 _x36 h4 h2 h0
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c822 h h21 h1 t h5 h10 h12
  have h23 : ¬ p false 1 4 := fun t => c450 h h7 _x2 h12 h21 t h5
  have h24 : ¬ p false 2 3 := fun t => c322 h h7 _x2 t h1 h21 h19
  exact c1230 h _x1 _x7 h23 h14 h9 h24 h15 h22
theorem c15261 (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 2 5 := fun t => c33 h _x24 h2 h0 t _x40 h1
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c153 h _x24 h2 h0 _x36 t h1
  have h6 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p true 2 4 := fun t => c15258 h t _x2 h2 _x40 _x24 _x36 h8 h1 h10 h0
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c15257 h h11 t _x2 h2 _x40 _x24 _x36 h7 h6 h9 h1 h10 h0
  have h14 : ¬ p false 3 5 := fun t => c15260 h t _x2 _x1 _x40 _x24 _x36 _x29 _x7
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c787 h h9 h0 _x36 t h15 h1
  have h17 : ¬ p true 3 6 := fun t => c781 h h9 h0 _x36 t h15 _x40
  have h18 : ¬ p true 0 2 := fun t => c77 h _x24 t h0 h9 _x40 h15
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c1593 h h18 t h11 h3 h6 h17 h5 h16)
  have h22 : ¬ p false 1 5 := fun t => c330 h h8 _x2 h4 t h10 h20
  have h23 : ¬ p false 1 4 := fun t => c210 h h8 _x2 h12 t h10 h20
  have h24 : ¬ p true 1 6 := fun t => c845 h t h9 _x40 h15 h21 _x36
  have h25 : ¬ p true 0 5 := fun t => c115 h t _x24 h21 h0 h9 _x40
  have h26 : ¬ p true 0 4 := fun t => c25 h t h2 h0 h21 h15 _x40
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h28 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h25)
  have h29 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h26)
  have h30 : ¬ p false 3 4 := fun t => c802 h h27 h10 t h12 h4 h19
  exact c7741 h h19 h22 h27 h4 h30 h29 h28 h13 h12 h23 h14
theorem c15262 (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 2 5 := fun t => c33 h _x24 h9 h8 t h0 h6
  have h11 : ¬ p true 4 6 := fun t => c153 h _x24 h9 h8 h1 t h6
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : ¬ p false 0 2 := fun t => c15261 h t _x1 h0 _x24 h1 _x29 _x7
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c173 h h14 h9 h5 h6 t h1
  have h16 : ¬ p true 1 6 := fun t => c221 h _x24 h14 h1 t h5 h6
  have h17 : ¬ p true 5 6 := fun t => c669 h _x24 h14 h1 t h0 h6
  have h18 : ¬ p true 1 5 := fun t => c81 h _x24 h14 h8 t h0 h6
  have h19 : ¬ p true 3 5 := fun t => c77 h _x24 h14 h8 h5 h0 t
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c1909 h t h18 h10 h19 h2 h16 h15 h11)
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h26 : ¬ p false 2 4 := fun t => c822 h h23 h7 h20 h3 t h12
  have h27 : ¬ p true 2 3 := fun t => c115 h h24 _x24 t h8 h5 h0
  have h28 : p true 2 4 := Classical.byContradiction (fun t => c13 h h26 t)
  have h29 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h27)
  have h30 : ¬ p false 1 4 := fun t => c14733 h h25 h2 h15 _x15 h9 h22 h28 _x24 t _x29 _x7
  have h31 : ¬ p false 0 3 := fun t => c358 h h4 t h29 h12 h23 h21
  have h32 : ¬ p false 0 5 := fun t => c376 h h4 t h12 h29 h7 h21
  have h33 : ¬ p false 3 4 := fun t => c850 h h21 h23 h12 h29 t h3
  exact c1036 h _x1 h13 h31 h32 h30 h26 h33 _x19
theorem c15263 (_x13 : p false 2 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t _x20 _x13
  have h1 : ¬ p false 2 3 := fun t => c154 h _x6 _x1 _x8 t _x13 _x20
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h4 : ¬ p true 1 5 := fun t => c779 h t _x28 _x36 h2 _x37 _x40
  have h5 : ¬ p true 5 6 := fun t => c753 h _x30 _x28 h3 h2 t _x40
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  exact c416 h _x2 _x1 h6 h7 _x20 _x13
theorem c15264 (_x31 : p true 1 5) (_x38 : ¬ p true 3 5) (_x26 : ¬ p true 0 5) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c81 h _x24 t _x28 _x31 _x40 _x37
  have h1 : ¬ p true 2 3 := fun t => c117 h _x25 _x24 t _x28 _x31 _x40
  exact c999 h _x22 h0 _x26 _x27 _x29 h1 _x38 _x39
theorem c15265 (_x35 : p true 2 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p true 3 6 := fun t => c249 h h3 _x24 t h1 h0 h2
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h8)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c15262 h t _x19 _x24 _x15 _x29 _x7)
  have h13 : ¬ p false 2 4 := fun t => c15263 h t _x2 h12 h10 h1 h11 h9 h2 h7 h6 h0
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c15258 h h14 _x2 t h10 _x24 h1 h9 h7 h6 h0
  have h16 : ¬ p true 0 5 := fun t => c123 h t _x24 h7 h2 h0 _x35
  have h17 : ¬ p true 3 5 := fun t => c129 h h3 _x24 t _x35 h0 h2
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h20 : ¬ p false 1 4 := fun t => c522 h h18 h12 t h11 h5 h19
  have h21 : ¬ p true 1 5 := fun t => c15264 h t h17 h16 h4 h3 h15 h10 _x24 h8 h7 _x29 h0
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h23 : ¬ p false 3 4 := fun t => c526 h h9 h12 h22 h19 t h11
  have h24 : ¬ p false 2 5 := fun t => c330 h h9 _x2 t h22 h6 h5
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c1466 h _x7 t h24 _x15 _x4 h20 h23 _x19)
  have h26 : ¬ p false 5 6 := fun t => c296 h _x2 h12 h22 t h5 h25
  have h27 : ¬ p false 1 6 := fun t => c328 h h18 _x2 h25 h5 t h22
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c21 h h26 t)
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c11 h h27 t)
  have h30 : ¬ p true 2 3 := fun t => c743 h h29 h0 t h7 h10 h28
  have h31 : ¬ p true 0 2 := fun t => c669 h _x24 t h1 h28 h10 h7
  exact c3587 h h8 h31 h15 h30 h29 h4 h2 _x29 h17 h1 _x35
theorem c15266 (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c15262 h t _x19 _x24 _x15 _x29 _x7)
  have h10 : ¬ p false 2 4 := fun t => c15263 h t _x2 h9 h6 h5 h8 h4 h7 h2 h1 h0
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c15258 h h11 _x2 t h6 _x24 h5 h4 h2 h1 h0
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h14 : ¬ p true 3 6 := fun t => c249 h h13 _x24 t h5 h0 h7
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p true 2 5 := fun t => c15265 h t _x4 _x2 _x19 _x24 _x15 _x29 _x7
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c330 h h4 _x2 h17 t h1 h15
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p true 0 5 := fun t => c125 h t _x24 h2 h11 h0 h19
  have h21 : ¬ p true 3 5 := fun t => c127 h h13 _x24 t h19 h0 h11
  exact c15264 h h19 h21 h20 h14 h13 h12 h6 _x24 h3 h2 _x29 h0
theorem c15267 (_x38 : p true 3 5) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c779 h _x31 _x28 _x36 t _x37 _x40
  have h1 : ¬ p true 0 5 := fun t => c123 h t _x24 _x37 _x30 _x28 _x35
  have h2 : ¬ p true 5 6 := fun t => c787 h _x30 _x28 _x36 t _x38 _x37
  have h3 : ¬ p true 4 6 := fun t => c783 h _x31 _x28 _x36 t _x37 _x38
  have h4 : ¬ p true 1 6 := fun t => c857 h t _x31 _x38 _x37 _x34 _x36
  have h5 : ¬ p true 0 4 := fun t => c129 h t _x24 _x38 _x35 _x28 _x30
  exact c3325 h h1 h5 _x22 h0 _x40 h3 _x30 h2 _x38 h4 _x28
theorem c15268 (_x31 : p true 1 5) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c123 h t _x24 _x37 _x30 _x28 _x35
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 3 6 := fun t => c779 h _x31 _x28 _x36 t _x37 _x40
  have h3 : ¬ p true 0 2 := fun t => c81 h _x24 t _x28 _x31 _x40 _x37
  have h4 : ¬ p true 3 5 := fun t => c15267 h t _x31 _x35 _x22 _x34 _x40 _x24 _x36 _x30 _x37 _x28
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c999 h _x22 h3 h0 _x27 _x29 t h4 h2)
  have h7 : ¬ p false 5 6 := fun t => c508 h _x4 _x1 h1 h5 t _x20
  have h8 : ¬ p true 5 6 := fun t => c837 h _x31 _x30 _x37 h6 _x36 t
  exact c21 h h7 h8
theorem c15269 (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 0 5 := fun t => c123 h t _x24 _x37 _x30 _x28 _x35
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c15268 h t _x35 _x4 _x22 _x34 _x1 _x40 _x24 _x36 _x20 _x27 _x30 _x37 _x29 _x28
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c608 h h2 _x4 _x20 t h0 h4
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c781 h _x30 _x28 _x36 h6 t _x40
  have h8 : ¬ p true 5 6 := fun t => c775 h _x30 _x28 _x35 t h6 _x37
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  exact c508 h _x4 _x1 h0 h9 h10 _x20
theorem c15270 (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c15262 h t _x19 _x24 _x15 _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h10 : ¬ p false 2 4 := fun t => c15263 h t _x2 h7 h6 h5 h4 h9 h2 h1 h8 h0
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c15258 h h11 _x2 t h6 _x24 h5 h9 h1 h8 h0
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c15266 h t _x2 _x19 _x24 _x15 _x29 _x7)
  have h14 : ¬ p true 2 5 := fun t => c15269 h t h13 h12 h11 h7 h6 _x24 h5 h4 h3 h2 h1 _x29 h0
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h17 : ¬ p true 3 6 := fun t => c779 h h16 h0 h5 t h1 h6
  have h18 : ¬ p true 0 5 := fun t => c125 h t _x24 h1 h11 h0 h16
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : ¬ p false 5 6 := fun t => c284 h _x2 h7 h8 h19 t h15
  have h22 : ¬ p false 3 5 := fun t => c648 h h13 _x2 h15 t h19 h4
  have h23 : ¬ p false 2 3 := fun t => c728 h h20 h13 h4 h19 t h15
  exact c1512 h _x7 h23 h10 _x15 _x10 h22 _x19 h21
theorem c15271 (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15262 h t _x19 _x24 _x15 _x29 _x7)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 2 4 := fun t => c15263 h t _x2 h0 h1 h2 h4 h5 h6 h7 h8 h9
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c15258 h h11 _x2 t h1 _x24 h2 h5 h7 h8 h9
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c15266 h t _x2 _x19 _x24 _x15 _x29 _x7)
  have h14 : ¬ p true 2 5 := fun t => c15269 h t h13 h12 h11 h0 h1 _x24 h2 h4 h3 h6 h7 _x29 h9
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c15270 h t _x2 _x19 _x24 _x15 _x29 _x7)
  have h17 : ¬ p false 3 4 := fun t => c98 h h13 _x2 h15 h16 h8 t
  have h18 : ¬ p false 3 6 := fun t => c330 h h5 _x2 h15 h16 h8 t
  have h19 : ¬ p false 1 6 := fun t => c452 h h13 _x2 h15 h16 t h4
  have h20 : ¬ p false 1 4 := fun t => c450 h h5 _x2 h15 h16 t h4
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c1812 h h20 h10 h17 _x19 h19 _x15 h18 t)
  have h23 : ¬ p true 3 5 := fun t => c781 h h6 h9 h2 h21 t h1
  have h24 : ¬ p false 3 5 := fun t => c508 h h13 h0 h8 t h22 h4
  exact c17 h h24 h23
theorem c15272 (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 2 := fun t => c15271 h t _x19 _x24 _x15 _x29 _x7
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c669 h _x24 h8 h1 t h6 h5
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c15262 h t _x19 _x24 _x15 _x29 _x7)
  have h13 : ¬ p true 3 5 := fun t => c77 h _x24 h8 h0 h2 h6 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c508 h t h12 h11 h14 h10 h4
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c249 h h16 _x24 t h1 h0 h2
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p true 1 5 := fun t => c81 h _x24 h8 h0 t h6 h5
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h22 : ¬ p false 3 4 := fun t => c526 h h21 h12 h20 h14 t h4
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c1476 h h7 _x7 _x14 _x15 h15 t h22 _x19)
  have h25 : ¬ p true 0 5 := fun t => c123 h t _x24 h5 h2 h0 h23
  have h26 : ¬ p false 0 5 := fun t => c522 h t h12 h24 h4 h18 h14
  exact c5 h h26 h25
theorem c15273 (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c15262 h t _x19 _x24 _x15 _x29 _x7)
  have h10 : ¬ p false 0 2 := fun t => c15271 h t _x19 _x24 _x15 _x29 _x7
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c669 h _x24 h11 h0 t h8 h5
  have h13 : ¬ p true 1 5 := fun t => c81 h _x24 h11 h7 t h8 h5
  have h14 : ¬ p true 3 5 := fun t => c77 h _x24 h11 h7 h4 h8 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h18 : ¬ p false 0 4 := fun t => c508 h t h9 h6 h17 h15 h2
  have h19 : ¬ p false 3 4 := fun t => c526 h h3 h9 h16 h17 t h2
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : ¬ p true 3 6 := fun t => c249 h h20 _x24 t h0 h7 h4
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c15272 h t _x19 _x24 _x15 _x29 _x7)
  have h24 : ¬ p false 2 3 := fun t => c274 h h3 h9 h6 t h23 h15
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c1481 h h10 _x7 h24 _x15 h18 t h19 _x19)
  have h27 : ¬ p true 0 5 := fun t => c115 h t _x24 h25 h7 h4 h8
  have h28 : ¬ p false 0 5 := fun t => c522 h t h9 h26 h2 h22 h17
  exact c5 h h28 h27
theorem c15274 (_x35 : p true 2 5) (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 5 := fun t => c123 h t _x24 h6 h5 h8 _x35
  have h10 : ¬ p true 3 6 := fun t => c289 h _x24 h1 h0 _x35 _x36 t
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : ¬ p false 2 3 := fun t => c630 h h11 _x2 t h12 h3 _x19
  have h14 : ¬ p false 3 5 := fun t => c642 h h11 _x2 _x13 h3 h12 t
  have h15 : ¬ p false 1 4 := fun t => c618 h h4 h11 _x19 t h7 h12
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h17 : ¬ p true 5 6 := fun t => c837 h h0 h5 h6 h16 _x36 t
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c640 h t _x2 _x13 _x19 h18 h12
  have h20 : ¬ p false 3 4 := fun t => c636 h h11 _x2 _x13 t h12 h18
  exact c1236 h _x1 _x7 h15 _x10 h19 h13 h20 h14
theorem c15275 (_x17 : p false 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 3 6 := fun t => c638 h h2 _x2 _x13 _x19 _x17 t
  have h5 : ¬ p false 2 3 := fun t => c626 h h2 _x2 t _x17 _x19 h1
  have h6 : ¬ p false 1 6 := fun t => c606 h _x5 _x4 h1 t h3 _x17
  have h7 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 _x13 t h3 _x17
  have h8 : ¬ p false 3 4 := fun t => c646 h h2 _x2 _x14 _x17 t h1
  have h9 : ¬ p false 0 3 := fun t => c690 h h2 t _x17 _x14 _x13 h1
  exact c1230 h _x1 _x7 h7 h6 h9 h5 h8 h4
theorem c15276 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : ¬ p false 2 3 := fun t => c728 h _x5 _x4 h1 _x18 t _x14
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c9378 h _x18 t _x10 _x17 _x2 _x7 h2 _x4 _x14 _x1 _x19 h1)
  exact c9435 h _x7 h4 _x10 h3 h1 _x19 _x14 _x17 _x2 h2 _x18
theorem c15277 (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 2 3 := fun t => c674 h h2 _x3 t _x14 _x19 h1
  have h5 : ¬ p false 1 6 := fun t => c216 h _x3 _x2 _x13 h1 t h3
  have h6 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 _x14 _x21 h1 t
  exact c1222 h _x1 _x7 _x10 h5 h4 h6 _x17 _x18
theorem c15278 (_x39 : p true 3 6) (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c15274 h t _x13 _x10 _x2 _x1 _x19 _x24 _x36 _x29 _x7
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 0 4 := fun t => c249 h t _x24 _x39 _x36 h10 h7
  have h12 : ¬ p true 0 5 := fun t => c369 h t _x24 _x39 _x36 h10 h2
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : ¬ p false 3 5 := fun t => c15275 h t h14 h13 h1 _x13 _x2 _x1 _x19 _x29 _x7
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c787 h h7 h10 _x36 t h16 h8
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c14612 h h3 h2 _x36 _x13 h18 h14 h5 h6 h13 _x24 t h9 _x7
  have h20 : ¬ p false 3 6 := fun t => c15276 h t h15 h14 h13 h1 _x10 _x2 _x1 _x19 _x29 _x7
  have h21 : ¬ p false 0 3 := fun t => c15277 h t h20 h18 h15 h1 _x13 _x10 _x2 _x1 _x19 _x29 _x7
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c1234 h _x1 _x7 h19 _x10 h21 t h15 h20)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c1233 h _x1 _x7 h19 _x10 h21 t h15 h20)
  exact c730 h h6 h14 h1 h22 h23 h5
theorem c15279 (_x34 : ¬ p true 2 4) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 4 6 := fun t => c153 h _x24 h2 h1 _x36 t h0
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p true 2 5 := fun t => c15274 h t h9 _x10 _x2 _x1 _x19 _x24 _x36 _x29 _x7
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p true 3 6 := fun t => c15278 h t h9 _x10 _x2 _x1 _x19 _x24 _x36 _x29 _x7
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c638 h h6 _x2 h9 _x19 t h13
  have h15 : ¬ p false 1 4 := fun t => c210 h h6 _x2 h9 t h8 h13
  have h16 : ¬ p false 3 4 := fun t => c650 h h6 _x2 h11 _x19 t h13
  have h17 : ¬ p false 0 3 := fun t => c652 h t _x2 h11 _x19 h5 h13
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c1236 h _x1 _x7 h15 _x10 h17 t h16 h14)
  have h20 : ¬ p true 5 6 := fun t => c787 h h7 h1 _x36 t h18 h0
  have h21 : ¬ p false 0 5 := fun t => c630 h t _x2 h19 h13 h5 _x19
  have h22 : ¬ p false 1 6 := fun t => c794 h t h8 h19 h11 _x19 h5
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : ¬ p true 0 2 := fun t => c75 h h23 t h1 h7 h0 h18
  exact c7754 h _x36 h3 h2 h4 h24 h25 h20 h10 h23 _x34 h1 h18
theorem c15280 (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c15279 h t _x10 _x2 _x1 _x19 _x24 _x36 _x29 _x7)
  have h9 : ¬ p true 3 6 := fun t => c169 h _x24 h0 h4 h8 _x36 t
  have h10 : ¬ p true 1 6 := fun t => c181 h _x24 h0 t _x36 h8 h5
  have h11 : ¬ p true 2 5 := fun t => c61 h _x24 h0 h7 t h8 h5
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h15 : ¬ p false 3 5 := fun t => c334 h h3 _x2 h14 t h6 h13
  have h16 : ¬ p false 2 3 := fun t => c794 h h13 h6 t h14 _x19 h2
  exact c9435 h _x7 h13 _x10 h16 h2 _x19 h14 h15 _x2 h3 h12
theorem c15281 (_x35 : p true 2 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 5 := fun t => c123 h t _x24 h4 h3 h6 _x35
  have h8 : ¬ p false 3 4 := fun t => c12592 h t _x17 h4 _x35 h3 h0 _x4 _x10 h5 h2
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c1230 h _x1 _x7 t _x11 _x3 _x12 h8 _x18)
  exact c90 h h9 _x2 _x13 h10 h5 _x17
theorem c15282 (_x17 : p false 3 5) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15280 h t _x2 _x1 _x19 _x24 _x36 _x29 _x7)
  have h1 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p false 1 6 := fun t => c446 h h2 _x2 _x13 _x19 h0 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 3 := fun t => c554 h h2 t h5 h0 _x19 h4
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 3 6 := fun t => c638 h h2 _x2 _x13 _x19 _x17 t
  have h10 : ¬ p false 2 3 := fun t => c626 h h2 _x2 t _x17 _x19 h4
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : ¬ p true 0 4 := fun t => c249 h t _x24 h11 _x36 h8 h7
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p true 2 5 := fun t => c15281 h t h13 h10 h9 _x17 h3 _x13 h6 h0 _x2 _x1 _x24 _x29 _x7
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c450 h h2 _x2 h15 h0 t h4
  have h17 : ¬ p false 3 4 := fun t => c646 h h2 _x2 h15 _x17 t h4
  exact c1230 h _x1 _x7 h16 h3 h6 h10 h17 h9
theorem c15283 (_x34 : ¬ p true 2 4) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15280 h t _x2 _x1 _x19 _x24 _x36 _x29 _x7)
  have h5 : ¬ p false 0 3 := fun t => c554 h h2 t h3 h4 _x19 h1
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 4 6 := fun t => c153 h _x24 h8 h7 _x36 t h6
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p false 1 6 := fun t => c446 h h2 _x2 h11 _x19 h4 t
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c221 h _x24 t _x36 h13 h10 h6
  have h15 : ¬ p false 3 5 := fun t => c15282 h t h11 _x2 _x1 _x19 _x24 _x36 _x29 _x7
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c787 h h10 h7 _x36 t h16 h6
  have h18 : ¬ p true 2 5 := fun t => c839 h h13 h10 h6 h16 t _x36
  have h19 : ¬ p true 0 5 := fun t => c7754 h _x36 h9 h8 h0 h13 h14 h17 h18 t _x34 h7 h16
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h23 : ¬ p false 2 3 := fun t => c322 h h2 _x2 t h3 h4 h20
  have h24 : ¬ p false 1 4 := fun t => c442 h h2 _x2 h11 t h4 h20
  have h25 : ¬ p false 3 6 := fun t => c330 h h2 _x2 h21 h4 h3 t
  have h26 : ¬ p false 3 4 := fun t => c94 h h22 _x2 h11 t h3 h4
  exact c10730 h _x7 _x2 h25 h26 h5 h1 h24 _x1 h23 h11 h22
theorem c15284 (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 4 6 := fun t => c153 h _x24 h2 h1 _x36 t h0
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 4 5 := fun t => c15261 h _x2 _x1 t _x24 _x36 _x29 _x7
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c15280 h t _x2 _x1 _x19 _x24 _x36 _x29 _x7)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c15283 h t _x2 _x1 _x19 _x24 _x36 _x29 _x7)
  have h11 : ¬ p true 3 6 := fun t => c169 h _x24 h2 h6 h10 _x36 t
  have h12 : ¬ p true 1 6 := fun t => c181 h _x24 h2 t _x36 h10 h0
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : ¬ p false 2 5 := fun t => c330 h h5 _x2 t h9 h7 h13
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c61 h _x24 h2 t h15 h10 h0
  have h17 : ¬ p true 0 5 := fun t => c123 h t _x24 h0 h6 h1 h15
  have h18 : ¬ p true 3 5 := fun t => c49 h _x24 h2 h6 h10 h15 t
  exact c1899 h h17 h16 h18 h8 h4 h12 h11 h3
theorem c15285 (_x10 : ¬ p false 1 5) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p true 4 5 := fun t => c81 h _x24 _x23 h9 h10 t h7
  have h12 : ¬ p true 2 5 := fun t => c101 h _x24 _x23 t h10 h6 h7
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c794 h h1 h8 t h13 _x19 h4
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c87 h t _x23 h15 h7 h6 h10
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p true 2 4 := fun t => c11511 h _x39 _x32 h12 h7 _x41 h2 h6 _x23 h11 t h3 h16
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c1894 h h16 h12 t h11 h3 _x32 _x39 _x41)
  have h20 : ¬ p true 0 4 := fun t => c10718 h h19 _x32 h9 _x23 t h7 _x39 _x41 h2 h15 h3 h16
  have h21 : ¬ p false 1 4 := fun t => c618 h h5 h17 _x19 t h8 h0
  have h22 : ¬ p false 3 4 := fun t => c620 h h5 h17 _x19 t h8 h1
  have h23 : ¬ p false 0 3 := fun t => c558 h h17 t h8 h1 h4 _x19
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h26 : p false 3 5 := Classical.byContradiction (fun t => c1236 h _x1 _x7 h21 _x10 h23 h14 h22 t)
  exact c10751 h h4 h25 h22 h21 _x1 h14 h26 h13 h24 h5 h17
theorem c15286 (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c123 h t _x24 _x37 _x30 _x28 _x35
  have h1 : ¬ p true 4 5 := fun t => c33 h _x24 _x22 _x28 _x35 t _x37
  have h2 : ¬ p true 1 5 := fun t => c101 h _x24 _x23 _x35 t _x30 _x37
  have h3 : ¬ p true 3 5 := fun t => c53 h _x23 _x22 _x30 _x37 t _x35
  exact c1899 h h0 h2 h3 h1 _x27 _x32 _x39 _x41
theorem c15287 (_x26 : p true 0 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c75 h _x26 _x23 _x28 _x30 _x37 t
  have h1 : ¬ p true 1 5 := fun t => c125 h _x26 _x24 _x37 _x34 _x28 t
  have h2 : ¬ p true 4 5 := fun t => c115 h _x26 _x24 _x33 _x28 _x30 t
  exact c1889 h h1 _x35 h0 h2 _x27 _x32 _x39 _x41
theorem c15288 (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 4 6 := fun t => c153 h _x24 h7 h6 _x36 t h4
  have h9 : ¬ p false 0 2 := fun t => c15284 h t _x1 _x19 _x24 _x36 _x29 _x7
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c221 h _x24 h10 _x36 t h3 h4
  have h12 : ¬ p true 3 6 := fun t => c173 h h10 h7 h3 h4 t _x36
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c15285 h t h12 h11 h10 h8 _x1 _x19 _x24 _x29 _x7)
  have h16 : ¬ p false 0 4 := fun t => c602 h h2 t _x19 h15 h5 h14
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c15286 h t h12 h11 h10 h8 h7 _x24 h0 h3 h4 h6
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c822 h h15 h5 h14 h1 t h19
  have h21 : ¬ p false 2 3 := fun t => c794 h h13 h5 t h19 _x19 h1
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : ¬ p true 0 5 := fun t => c15287 h t h23 h22 h18 h12 h11 h10 h8 _x24 h0 h3 h4 h6
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c11511 h h12 h11 h18 h4 h8 h7 h3 h10 t h22 h0 h24)
  have h26 : ¬ p true 3 5 := fun t => c10718 h t h11 h6 h10 h17 h4 h12 h8 h7 h23 h0 h24
  have h27 : ¬ p true 1 5 := fun t => c81 h _x24 h10 h6 t h25 h4
  exact c1909 h h24 h27 h18 h26 h0 h11 h12 h8
theorem c15289 (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h8 : ¬ p false 3 5 := fun t => c506 h h3 _x1 h1 t _x19 h7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c787 h h5 h4 _x36 t h9 h6
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c502 h h3 _x1 h1 t _x19 h11
  have h13 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 h1 t h7 _x13
  have h14 : ¬ p false 2 3 := fun t => c154 h h3 _x1 h1 t _x13 h7
  have h15 : ¬ p false 1 6 := fun t => c428 h _x2 _x1 t h11 _x19 _x13
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c1212 h _x7 t _x10 h15 h14 h12 h8 h13)
  have h18 : ¬ p true 2 5 := fun t => c841 h h0 h5 h6 h16 _x36 t
  have h19 : ¬ p false 2 5 := fun t => c404 h _x2 _x1 h17 h7 h11 t
  exact c14 h h19 h18
theorem c15290 (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15288 h t _x19 _x24 _x36 _x29 _x7)
  have h5 : ¬ p false 3 5 := fun t => c506 h h1 h4 h3 t _x19 h2
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p false 2 4 := fun t => c15289 h t _x10 _x2 h4 _x19 _x36 _x29 _x7
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c833 h h10 h7 h12 _x36 t h6
  have h14 : ¬ p true 0 5 := fun t => c125 h t _x24 h8 h12 h9 h10
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  exact c510 h h16 h4 h3 h15 h2 _x19
theorem c15291 (_x18 : p false 3 6) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c284 h _x2 _x1 _x8 _x18 _x21 t
  have h1 : ¬ p false 0 5 := fun t => c510 h t _x1 _x8 _x18 _x20 _x19
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  exact c123 h h3 _x24 _x37 _x30 _x28 h2
theorem c15292 (_x2 : p false 0 2) (_x24 : p true 0 3) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15273 h t _x24 _x15 _x29 _x7)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15288 h t h2 _x24 h1 _x29 _x7)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h10 : ¬ p false 3 5 := fun t => c506 h h5 h3 h0 t h2 h9
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c787 h h7 h6 h1 t h11 h8
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c502 h h5 h3 h0 t h2 h13
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c15290 h t _x2 h2 _x24 h1 _x29 _x7)
  have h16 : ¬ p false 0 3 := fun t => c554 h h5 t h0 h15 h2 h9
  have h17 : ¬ p false 2 3 := fun t => c322 h h5 _x2 t h0 h15 h13
  have h18 : ¬ p false 2 4 := fun t => c416 h _x2 h3 h15 h13 h9 t
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h21 : ¬ p false 3 6 := fun t => c15291 h t _x2 h13 h3 h2 _x24 h9 h7 h8 h0 h6
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c1413 h _x7 h18 t _x15 h16 h14 h10 h21)
  have h24 : ¬ p true 1 6 := fun t => c13344 h h1 h6 h8 t h22 h7 h11 h20 h19
  have h25 : ¬ p false 1 6 := fun t => c424 h _x2 h3 t h9 h2 h23
  exact c11 h h25 h24
theorem c15293 (_x24 : p true 0 3) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c15273 h t _x24 _x15 _x29 _x7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c15288 h t h8 _x24 h0 _x29 _x7)
  have h10 : ¬ p false 3 5 := fun t => c506 h h3 h9 h6 t h8 h2
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c787 h h4 h7 h0 t h11 h5
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c502 h h3 h9 h6 t h8 h13
  have h15 : ¬ p false 0 2 := fun t => c15292 h t _x24 _x15 _x29 _x7
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c221 h _x24 h16 h0 t h4 h5
  have h18 : ¬ p true 0 5 := fun t => c75 h t h16 h7 h4 h5 h11
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : ¬ p false 3 6 := fun t => c510 h h20 h9 h6 t h2 h8
  have h22 : ¬ p false 0 3 := fun t => c558 h h20 t h6 h19 h2 h8
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c7699 h h21 t _x15 h15 _x7 h19 h8 h20 h22 h3 h10)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c1428 h h15 _x7 t _x15 h22 h14 h10 h21)
  exact c422 h h20 h9 h19 h2 h24 h23
theorem c15294 (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 4 := fun t => c421 h t h1 h0 _x36 h3 h2
  have h5 : ¬ p true 3 5 := fun t => c839 h h0 _x30 _x37 t h3 _x36
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : ¬ p false 5 6 := fun t => c628 h h6 _x2 _x12 h7 t _x20
  have h9 : ¬ p false 0 5 := fun t => c642 h t _x2 _x13 _x20 _x18 h7
  exact c8278 h _x11 _x9 _x14 h9 h8 _x13 _x6 _x1 _x18 _x19 h6
theorem c15295 (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 1 4 := fun t => c210 h h2 _x2 h3 t _x8 _x18
  have h5 : ¬ p false 1 6 := fun t => c216 h _x3 _x2 h3 _x20 t _x8
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c861 h h6 _x31 h1 _x37 t _x36
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c15294 h t h8 h5 h4 h3 _x18 _x2 _x1 _x19 _x36 _x20 h2 _x30 _x37)
  have h10 : ¬ p false 3 5 := fun t => c690 h h2 _x3 t h9 h3 _x20
  have h11 : ¬ p false 0 5 := fun t => c702 h t _x3 _x18 _x20 h3 h9
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : ¬ p true 5 6 := fun t => c787 h _x30 _x28 _x36 t h12 _x37
  have h15 : ¬ p true 4 6 := fun t => c783 h _x31 _x28 _x36 t _x37 h12
  have h16 : ¬ p true 2 5 := fun t => c839 h h6 _x30 _x37 h12 t _x36
  have h17 : ¬ p true 0 2 := fun t => c75 h h13 t _x28 _x30 _x37 h12
  exact c7754 h _x36 h15 h0 _x27 h6 h17 h14 h16 h13 _x34 _x28 h12
theorem c15296 (_x13 : p false 2 4) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x3 : p false 0 3) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x37 : p true 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c216 h _x3 _x2 _x13 _x20 t _x8
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 0 5 := fun t => c419 h t _x22 h1 _x36 _x34 _x40
  have h3 : ¬ p true 3 5 := fun t => c857 h h1 _x31 t _x37 _x34 _x36
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  exact c642 h h4 _x2 _x13 _x20 _x18 h5
theorem c15297 (_x26 : p true 0 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c419 h _x26 _x22 t _x36 _x34 _x40
  have h1 : ¬ p true 4 6 := fun t => c391 h _x26 _x22 _x28 _x36 t _x40
  have h2 : ¬ p true 5 6 := fun t => c397 h _x26 _x22 _x30 _x34 _x36 t
  have h3 : ¬ p true 2 3 := fun t => c23 h _x26 _x22 _x28 t _x37 _x40
  exact c1754 h _x24 _x29 h3 _x38 _x27 h0 h1 h2
theorem c15298 (_x11 : ¬ p false 1 6) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c11949 h _x11 _x10 t _x20 _x15 _x1 _x14 h1 _x13 _x6 h0)
  have h8 : ¬ p true 2 3 := fun t => c861 h h6 h3 _x40 _x37 t h5
  have h9 : ¬ p true 0 4 := fun t => c421 h t h4 h6 h5 h2 _x40
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c3058 h _x26 h9 t _x39 _x29 h8 _x38 h5 _x40 h2 _x30)
  have h12 : ¬ p false 5 6 := fun t => c628 h h10 _x2 h7 h1 t _x20
  have h13 : ¬ p true 5 6 := fun t => c429 h h11 h4 h6 t _x40 _x34
  exact c21 h h12 h13
theorem c15299 (_x38 : ¬ p true 3 5) (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 3 6 := fun t => c779 h h2 _x28 h1 t _x37 _x40
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : ¬ p true 0 5 := fun t => c15297 h t _x38 _x34 h4 _x40 _x24 h1 _x27 _x30 _x37 _x29 _x28
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c15298 h t h8 _x38 _x14 _x13 _x34 h3 _x10 _x2 _x1 _x40 _x15 _x20 h5 _x30 _x37 _x29)
  have h11 : ¬ p false 0 4 := fun t => c606 h h9 t _x20 h10 h6 h7
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c421 h h12 h4 t h1 h0 _x40
  have h14 : ¬ p true 5 6 := fun t => c393 h h12 h4 _x28 h1 t _x40
  have h15 : ¬ p true 2 3 := fun t => c59 h h12 h4 h2 h0 t _x37
  have h16 : ¬ p true 4 6 := fun t => c409 h h12 h4 h2 h0 h1 t
  exact c1754 h _x24 _x29 h15 _x38 _x27 h13 h16 h14
theorem c15300 (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 3 6 := fun t => c779 h h1 _x28 h0 t _x37 _x40
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c15299 h t _x14 _x13 _x34 _x10 _x2 _x1 _x40 _x24 _x15 _x20 _x27 _x30 _x37 _x29 _x28)
  have h6 : ¬ p true 5 6 := fun t => c787 h _x30 _x28 h0 t h5 _x37
  have h7 : ¬ p true 4 6 := fun t => c783 h h1 _x28 h0 t _x37 h5
  have h8 : ¬ p true 1 6 := fun t => c839 h t _x30 _x37 h5 h4 h0
  have h9 : ¬ p true 0 2 := fun t => c65 h t h3 h1 h5 _x37 _x34
  have h10 : ¬ p true 0 5 := fun t => c27 h t h3 _x28 _x34 _x37 h5
  have h11 : ¬ p true 0 4 := fun t => c31 h t h3 _x28 h4 h5 _x37
  exact c1138 h h9 _x24 h11 h10 h8 h2 h7 h6
theorem c15301 (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : ¬ p false 2 4) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 6 := fun t => c334 h h2 _x2 _x14 _x17 h3 t
  have h5 : ¬ p false 0 4 := fun t => c648 h t _x2 _x14 _x17 _x18 h1
  have h6 : ¬ p false 3 4 := fun t => c646 h h2 _x2 _x14 _x17 t h1
  exact c1276 h _x1 _x7 _x10 h4 h5 _x13 h6 _x19
theorem c15302 (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c15295 h t h11 _x18 _x2 _x1 _x19 h3 h4 h6 h5 h7 h8 h9 h10)
  have h13 : ¬ p false 2 4 := fun t => c15296 h t h12 h11 _x18 _x2 h0 h1 h3 h4 h6 h8 h9
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c15300 h t h13 h12 _x10 _x2 _x1 h1 h2 _x15 h6 h5 h7 h8 _x29 h10)
  have h15 : ¬ p false 3 5 := fun t => c15301 h t h14 h13 _x10 _x18 _x2 _x1 _x19 _x29 _x7
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c787 h h7 h10 h4 t h16 h8
  have h18 : ¬ p true 1 6 := fun t => c857 h t h11 h16 h8 h12 h4
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  exact c336 h h3 _x2 h14 h19 h20 h9
theorem c15303 (_x13 : p false 2 4) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c330 h _x6 _x2 t _x10 _x8 _x18
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 1 4 := fun t => c210 h _x6 _x2 _x13 t _x8 _x18
  have h5 : ¬ p false 1 6 := fun t => c216 h _x3 _x2 _x13 _x20 t _x8
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 0 4 := fun t => c421 h t h2 h6 _x36 h1 h3
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c556 h h8 _x3 _x8 _x10 t _x20
  have h10 : ¬ p false 0 5 := fun t => c608 h t h8 _x20 _x18 _x8 _x10
  exact c8278 h h5 h4 h0 h10 h9 _x13 _x6 _x1 _x18 _x19 h8
theorem c15304 (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x22 : p true 0 1) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 2 5 := fun t => c330 h h1 _x2 t _x10 h2 _x18
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h14 : ¬ p true 0 5 := fun t => c15297 h t _x38 _x34 _x22 h5 h6 h8 h0 h10 h11 _x29 h12
  have h15 : ¬ p false 1 4 := fun t => c570 h h1 h7 h13 _x10 t h9
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h17 : ¬ p false 3 4 := fun t => c610 h h1 h16 _x10 h2 t h9
  have h18 : ¬ p false 0 4 := fun t => c608 h h16 t h9 _x18 h2 _x10
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c1466 h _x7 t h3 _x15 h18 h15 h17 _x19)
  have h21 : ¬ p true 1 6 := fun t => c421 h h19 _x22 t h8 h4 h5
  have h22 : ¬ p false 1 6 := fun t => c328 h h16 _x2 h20 _x18 t _x10
  exact c11 h h22 h21
theorem c15305 (_x18 : p false 3 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c15302 h t _x18 _x2 _x1 _x19 _x15 _x29 _x7)
  have h12 : ¬ p false 2 5 := fun t => c330 h h6 _x2 t h11 h9 _x18
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p false 2 4 := fun t => c15303 h t h11 _x18 _x2 _x1 _x19 h2 h3 h5 h6 h9
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c15304 h t h15 h11 _x18 _x2 h0 _x19 _x15 _x29 _x7)
  have h17 : ¬ p true 5 6 := fun t => c787 h h7 h10 h3 t h16 h8
  have h18 : ¬ p true 0 4 := fun t => c31 h t h0 h10 h13 h16 h8
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  exact c556 h h20 h2 h9 h11 h19 h5
theorem c15306 (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 3 6 := fun t => c15305 h t _x2 _x1 _x19 _x15 _x29 _x7
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c781 h h8 h11 h4 h13 t h1
  have h15 : ¬ p true 0 4 := fun t => c151 h t h0 h11 h4 h13 h9
  have h16 : ¬ p true 1 5 := fun t => c779 h t h11 h4 h13 h9 h1
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h20 : ¬ p false 5 6 := fun t => c556 h h18 h3 h10 h19 t h6
  have h21 : ¬ p false 1 6 := fun t => c572 h h18 h3 h17 h19 t h6
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h23 : ¬ p true 2 5 := fun t => c775 h h8 h11 t h22 h13 h9
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h25 : ¬ p false 3 4 := fun t => c646 h h7 _x2 h24 h17 t h6
  exact c12355 h h21 h16 _x2 h25 h1 h24 h15 h18 h2 h9 h19 h0 h11 h10 h5
theorem c15307 (_x26 : p true 0 5) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c75 h _x26 _x23 _x28 _x30 _x37 t
  have h1 : ¬ p true 1 6 := fun t => c459 h _x26 _x23 _x36 t _x30 _x40
  exact c1754 h _x24 _x29 _x33 h0 _x27 h1 _x41 _x42
theorem c15308 (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 6 := fun t => c173 h h2 h0 _x30 _x37 t h1
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c401 h h2 h0 _x30 _x40 t h1
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p true 2 3 := fun t => c69 h h2 h0 h9 _x40 _x37 t
  have h11 : ¬ p true 4 6 := fun t => c413 h h2 h0 h9 _x40 t h1
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p true 0 5 := fun t => c15307 h t h11 h10 h5 h2 _x40 _x24 h1 _x27 _x30 _x37 _x29 _x28
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c672 h h14 h7 h12 t _x20 h6
  have h16 : ¬ p false 2 5 := fun t => c13350 h h8 h12 _x10 h7 t _x1 _x20 h14 h6
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : ¬ p true 3 5 := fun t => c65 h h2 h0 h9 t _x37 h17
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c1754 h _x24 _x29 h10 h19 _x27 t h11 h5)
  have h22 : ¬ p false 0 4 := fun t => c11953 h _x2 _x10 _x20 _x15 h4 t _x1 h16 h20 h15 h8 h14
  have h23 : ¬ p true 0 4 := fun t => c421 h t h0 h21 h1 h18 _x40
  exact c4 h h22 h23
theorem c15309 (_x13 : p false 2 4) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x22 : p true 0 1) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c556 h t _x3 _x8 _x10 _x21 _x20
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 2 5 := fun t => c822 h _x10 _x8 _x18 _x20 _x13 t
  have h4 : ¬ p false 2 3 := fun t => c792 h _x10 _x8 t _x13 _x20 _x21
  have h5 : ¬ p false 1 4 := fun t => c14948 h _x22 _x20 _x6 _x13 h1 _x21 _x3 t _x37 _x8 _x28
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c1471 h _x2 h4 h3 _x15 h0 h5 t _x19)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : ¬ p false 0 5 := fun t => c610 h _x6 t _x10 _x8 h6 _x20
  have h9 : ¬ p true 0 5 := fun t => c23 h t _x22 _x28 h7 _x37 h2
  exact c5 h h8 h9
theorem c15310 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h6 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 0 2 := fun t => c15306 h t _x1 _x19 _x15 _x29 _x7
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h14 : ¬ p true 5 6 := fun t => c401 h h13 h8 h12 h11 t h10
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p true 3 6 := fun t => c173 h h13 h8 h12 h2 t h10
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c15308 h t h9 _x1 h11 h6 _x15 h5 h3 h12 h2 _x29 h0)
  have h19 : ¬ p false 2 4 := fun t => c15309 h t h18 h17 h15 h9 h8 _x19 h7 _x15 h5 h4 h2 h1 h0
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p false 0 4 := fun t => c556 h t h7 h1 h18 h15 h5
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h23 : ¬ p true 3 5 := fun t => c53 h h13 h8 h12 h2 t h22
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h23)
  have h25 : ¬ p true 0 5 := fun t => c15297 h t h23 h20 h8 h11 h6 h10 h3 h12 h2 _x29 h0
  have h26 : ¬ p false 1 4 := fun t => c570 h h4 h7 h24 h18 t h5
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h25)
  have h28 : p false 3 4 := Classical.byContradiction (fun t => c1476 h h9 _x7 _x14 _x15 h21 h26 t _x19)
  exact c610 h h4 h27 h18 h1 h28 h5
theorem c15311 (_x38 : ¬ p true 3 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c15310 h t _x1 _x19 _x15 _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h7 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 0 2 := fun t => c15306 h t _x1 _x19 _x15 _x29 _x7
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h15 : ¬ p true 5 6 := fun t => c401 h h14 h9 h13 h12 t h11
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p true 3 6 := fun t => c173 h h14 h9 h13 h3 t h11
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c15308 h t h10 _x1 h12 h7 _x15 h6 h4 h13 h3 _x29 h1)
  have h20 : ¬ p false 2 4 := fun t => c15309 h t h19 h18 h16 h10 h9 _x19 h8 _x15 h6 h5 h3 h2 h1
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p false 0 4 := fun t => c556 h t h8 h2 h19 h16 h6
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h25 : ¬ p true 0 5 := fun t => c15297 h t _x38 h21 h9 h12 h7 h11 h4 h13 h3 _x29 h1
  have h26 : ¬ p false 1 4 := fun t => c570 h h5 h8 h24 h19 t h6
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h25)
  have h28 : ¬ p false 3 4 := fun t => c610 h h5 h27 h19 h2 t h6
  have h29 : p false 2 3 := Classical.byContradiction (fun t => c1481 h h10 _x7 t _x15 h22 h26 h28 _x19)
  have h30 : ¬ p false 1 6 := fun t => c358 h h5 h8 h29 h0 h19 t
  have h31 : p true 1 6 := Classical.byContradiction (fun t => c11 h h30 t)
  have h32 : ¬ p true 2 5 := fun t => c421 h h23 h9 h31 h11 t h12
  have h33 : ¬ p true 1 5 := fun t => c461 h h23 h14 h11 h31 t h12
  have h34 : ¬ p true 2 3 := fun t => c179 h h23 h9 h31 h11 t h3
  exact c1705 h h7 _x29 h34 h17 h25 h33 h32 h15
theorem c15312 (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 0 2 := fun t => c15306 h t _x1 _x19 _x15 _x29 _x7
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c401 h h13 h11 h7 h0 t h3
  have h15 : ¬ p true 3 6 := fun t => c173 h h13 h11 h7 h8 t h3
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c15308 h t h12 _x1 h0 h1 _x15 h5 h4 h7 h8 _x29 h10)
  have h19 : ¬ p false 2 4 := fun t => c15309 h t h18 h17 h16 h12 h11 _x19 h2 _x15 h5 h6 h8 h9 h10
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c15311 h t _x1 _x19 _x15 _x29 _x7)
  have h22 : ¬ p true 0 5 := fun t => c27 h t h11 h10 h20 h8 h21
  have h23 : ¬ p true 2 5 := fun t => c53 h h13 h11 h7 h8 h21 t
  have h24 : ¬ p true 2 3 := fun t => c57 h h13 h11 h7 h0 h21 t
  have h25 : ¬ p true 1 5 := fun t => c65 h h13 h11 t h21 h8 h20
  exact c1705 h h1 _x29 h24 h15 h22 h25 h23 h14
theorem c15313 (_x22 : p true 0 1) (_x31 : p true 1 5) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c779 h _x31 _x28 _x36 t _x37 _x40
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t h2 _x1 _x2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 5 6 := fun t => c393 h h4 _x22 _x28 _x36 t _x40
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c284 h _x2 _x1 h5 h1 h7 t
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c421 h h4 _x22 t _x36 h9 _x40
  have h11 : ¬ p true 3 5 := fun t => c31 h h4 _x22 _x28 h9 t _x37
  have h12 : ¬ p true 2 3 := fun t => c59 h h4 _x22 _x31 h9 t _x37
  have h13 : ¬ p true 4 6 := fun t => c409 h h4 _x22 _x31 h9 _x36 t
  exact c1754 h _x24 _x29 h12 h11 _x27 h10 h13 h6
theorem c15314 (_x26 : p true 0 5) (_x38 : ¬ p true 3 5) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c469 h _x26 _x25 _x30 _x28 _x36 t
  have h1 : ¬ p true 4 6 := fun t => c489 h _x26 _x25 t _x36 _x28 _x31
  have h2 : ¬ p true 1 6 := fun t => c481 h _x26 _x25 _x34 _x36 t _x31
  have h3 : ¬ p true 2 3 := fun t => c141 h _x26 _x25 _x37 t _x28 _x31
  exact c1754 h _x24 _x29 h3 _x38 _x27 h2 h1 h0
theorem c15315 (_x42 : p true 5 6) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c465 h _x25 t _x36 _x42 _x31 _x30
  have h1 : ¬ p true 2 3 := fun t => c837 h _x31 _x30 _x37 t _x36 _x42
  exact c999 h _x22 h0 _x26 _x27 _x29 h1 _x38 _x39
theorem c15316 (_x38 : ¬ p true 3 5) (_x31 : p true 1 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h7 : ¬ p true 0 1 := fun t => c15313 h t _x31 _x2 h6 h5 h4 h3 h2 h1 _x29 h0
  have h8 : ¬ p true 3 6 := fun t => c779 h _x31 h0 h3 t h1 h5
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h11 : ¬ p false 0 4 := fun t => c4881 h t h10 h6 _x2
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h17 : ¬ p false 2 4 := fun t => c15263 h t _x2 h6 h5 h3 h16 h15 h14 h1 h13 h0
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h20 : ¬ p true 0 5 := fun t => c15314 h t _x38 _x31 h12 h18 h4 h3 h2 h14 h1 _x29 h0
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p false 1 4 := fun t => c522 h h21 h6 t h16 h9 h19
  have h23 : ¬ p true 5 6 := fun t => c15315 h t h20 _x38 h7 h8 _x31 h12 h3 h2 h14 h1 _x29
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h25 : ¬ p false 3 4 := fun t => c504 h h21 h6 h13 t h16 h24
  have h26 : ¬ p false 1 6 := fun t => c15019 h t h25 _x19 _x15 _x2 h11 h24 h21 h22 h10 h13 _x7
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h26 t)
  have h28 : ¬ p true 0 2 := fun t => c461 h h12 t h3 h27 _x31 h5
  have h29 : ¬ p true 2 3 := fun t => c861 h h27 _x31 h5 h1 t h3
  exact c999 h h7 h28 h20 h2 _x29 h29 _x38 h8
theorem c15317 (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t h1 h2 _x2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h9 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h9)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p false 2 4 := fun t => c15263 h t _x2 h2 h13 h12 h11 h10 h8 h7 h6 h5
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h17 : ¬ p true 3 6 := fun t => c779 h h16 h5 h12 t h7 h13
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p true 0 1 := fun t => c15313 h t h16 _x2 h2 h13 h0 h12 h9 h7 _x29 h5
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c15316 h t h16 _x2 _x19 _x15 _x29 _x7)
  have h21 : ¬ p true 5 6 := fun t => c787 h h8 h5 h12 t h20 h7
  have h22 : ¬ p true 4 6 := fun t => c783 h h16 h5 h12 t h7 h20
  have h23 : ¬ p true 1 6 := fun t => c857 h t h16 h20 h7 h15 h12
  have h24 : ¬ p true 0 2 := fun t => c79 h h4 t h5 h16 h20 h7
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h27 : p true 0 5 := Classical.byContradiction (fun t => c1153 h h19 h24 h0 t h23 h17 h22 h21)
  have h28 : ¬ p false 2 5 := fun t => c284 h _x2 h2 h6 h18 h25 t
  have h29 : ¬ p true 2 3 := fun t => c131 h h27 h4 h8 h5 t h20
  have h30 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h29)
  have h31 : ¬ p false 0 5 := fun t => c324 h t _x2 h30 h6 h26 h25
  have h32 : ¬ p false 1 4 := fun t => c176 h _x2 h2 t h11 h18 h30
  have h33 : ¬ p false 3 5 := fun t => c308 h _x2 h2 h26 h25 t h30
  have h34 : ¬ p false 3 4 := fun t => c188 h _x2 h2 h26 h11 t h30
  exact c1786 h h3 h32 h14 h34 h31 _x10 h28 h33
theorem c15318 (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15317 h t _x2 _x19 _x15 _x29 _x7)
  have h1 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h4 : ¬ p false 0 4 := fun t => c4881 h t h2 h3 _x2
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h10 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h10)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h15 : ¬ p false 2 4 := fun t => c15263 h t _x2 h3 h14 h13 h12 h11 h9 h8 h7 h6
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p false 3 6 := fun t => c15304 h _x38 h16 h0 t _x2 _x22 _x19 _x15 _x29 _x7
  have h18 : ¬ p true 3 6 := fun t => c151 h h5 _x22 h6 h13 t h8
  exact c18 h h17 h18
theorem c15319 (_x18 : p false 3 6) (_x38 : ¬ p true 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c15318 h t _x38 _x2 _x19 _x15 _x29 _x7
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15317 h t _x2 _x19 _x15 _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : ¬ p false 1 4 := fun t => c570 h h5 h3 h7 h1 t h6
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h10 : ¬ p false 3 4 := fun t => c526 h h5 h9 h1 h7 t h6
  have h11 : ¬ p false 0 4 := fun t => c4881 h t h3 h9 _x2
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h19 : ¬ p false 2 5 := fun t => c330 h h5 _x2 t h1 h17 _x18
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c1466 h _x7 t h19 _x15 h11 h8 h10 _x19)
  have h22 : ¬ p false 5 6 := fun t => c296 h _x2 h9 h1 t _x18 h21
  have h23 : ¬ p false 1 6 := fun t => c326 h h5 _x2 h21 h7 h1 t
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h26 : ¬ p true 3 6 := fun t => c775 h h15 h18 h20 h24 t h16
  have h27 : ¬ p true 0 2 := fun t => c457 h h12 t h20 h24 h25 h15
  have h28 : ¬ p true 2 3 := fun t => c743 h h25 h18 t h16 h13 h24
  exact c3587 h h4 h27 h0 h28 h25 h26 h15 _x29 _x38 h14 h20
theorem c15320 (_x12 : p false 2 3) (_x18 : ¬ p false 3 6) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 5 6 := fun t => c322 h _x6 _x2 _x12 _x8 _x10 t
  have h2 : ¬ p false 1 6 := fun t => c326 h _x6 _x2 _x12 _x17 _x10 t
  exact c12539 h _x18 _x15 h2 _x17 h0 _x9 h1 _x12 _x4 _x2 _x10 _x1 _x28 _x8
theorem c15321 (_x38 : ¬ p true 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15317 h t _x2 _x19 _x15 _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h11 : ¬ p false 2 4 := fun t => c15263 h t _x2 h10 h9 h8 h7 h6 h4 h3 h2 h1
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c4881 h t h14 h10 _x2
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h17 : ¬ p true 1 5 := fun t => c15316 h _x38 t _x2 _x19 _x15 _x29 _x7
  have h18 : ¬ p false 3 4 := fun t => c526 h h6 h10 h0 h16 t h7
  have h19 : ¬ p false 1 4 := fun t => c570 h h6 h14 h16 h0 t h7
  have h20 : ¬ p false 3 6 := fun t => c15319 h t _x38 _x2 _x19 _x15 _x29 _x7
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p false 2 3 := fun t => c15320 h t h20 h19 h16 h0 h15 _x2 h10 _x15 h6 h2 h1
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c1466 h _x7 h22 t _x15 h15 h19 h18 _x19)
  have h25 : ¬ p true 5 6 := fun t => c753 h h4 h1 h23 h21 t h9
  have h26 : ¬ p false 1 6 := fun t => c334 h h6 _x2 h24 h16 h2 t
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h26 t)
  have h28 : ¬ p true 2 5 := fun t => c771 h h27 h1 t h9 h3 h21
  exact c13166 h h28 h4 h25 h27 h17 h3 h21 h23 h1 h12 h8
theorem c15322 (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 4 := fun t => c4881 h t h3 h0 _x2
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c15317 h t _x2 _x19 _x15 _x29 _x7)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c15321 h t _x2 _x19 _x15 _x29 _x7)
  have h15 : ¬ p true 5 6 := fun t => c787 h h7 h10 h4 t h14 h8
  have h16 : ¬ p true 3 6 := fun t => c781 h h7 h10 h4 t h14 h1
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : ¬ p false 2 3 := fun t => c296 h _x2 h0 h13 h17 h18 t
  have h20 : ¬ p false 2 5 := fun t => c284 h _x2 h0 h9 h18 h17 t
  have h21 : ¬ p false 3 4 := fun t => c536 h h3 h0 h13 h17 h6 t
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c1466 h _x7 h19 h20 _x15 h11 t h21 _x19)
  have h24 : ¬ p true 0 5 := fun t => c131 h t h12 h7 h10 h22 h14
  have h25 : ¬ p false 0 5 := fun t => c552 h t h3 h9 h23 h6 h17
  exact c5 h h25 h24
theorem c15323 (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 3 6 := fun t => c779 h _x31 h2 h3 t h1 h0
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c15322 h t _x19 _x15 _x29 _x7
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h9 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h11)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p true 1 6 := fun t => c861 h t _x31 h0 h1 _x33 h3
  have h16 : ¬ p true 5 6 := fun t => c837 h _x31 h13 h1 _x33 h3 t
  have h17 : ¬ p true 0 5 := fun t => c87 h t h7 _x33 h1 h13 _x31
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h21 : ¬ p false 0 4 := fun t => c606 h h20 t h12 h18 h14 _x17
  exact c15117 h _x14 h21 _x17 h8 h20 _x15 h5 h6 h19 _x19 h10 h14 _x7
theorem c15324 (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 2 4 := fun t => c154 h h2 h4 h3 h5 t h1
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h13 : ¬ p true 3 6 := fun t => c779 h h12 h10 h11 t h9 h8
  have h14 : ¬ p false 0 2 := fun t => c15322 h t _x19 _x15 _x29 _x7
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h19 : ¬ p true 0 1 := fun t => c401 h h15 t h18 h8 _x42 h11
  have h20 : ¬ p true 0 4 := fun t => c465 h t h15 h11 _x42 h12 h18
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c994 h h19 h20 t h0 _x29 _x33 _x38 h13)
  have h23 : ¬ p false 5 6 := fun t => c508 h h21 h4 h3 h7 t h1
  have h24 : ¬ p true 1 6 := fun t => c459 h h22 h15 h11 t h18 h8
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c1524 h h14 _x7 h6 _x15 t _x10 _x19 h23)
  have h26 : ¬ p false 1 6 := fun t => c14083 h t h6 h1 h14 h21 h23 h17 h25 _x10 _x15 h3 _x7
  exact c11 h h26 h24
theorem c15325 (_x14 : ¬ p false 2 5) (_x38 : ¬ p true 3 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 3 6 := fun t => c779 h h5 h3 h4 t h2 h1
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c15322 h t _x19 _x15 _x29 _x7
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h10 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h12)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h17 : ¬ p true 2 3 := fun t => c15323 h t _x14 h0 h5 _x19 _x15 _x29 _x7
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c154 h h14 h9 h16 h18 t h13
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 5 6 := fun t => c15324 h t h17 _x38 _x10 _x19 _x15 _x29 _x7
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 0 4 := fun t => c508 h t h9 h16 h0 h22 h13
  have h24 : ¬ p false 0 5 := fun t => c15117 h _x14 h23 h0 h9 t _x15 h7 h8 h22 _x19 h11 h16 _x7
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h23 t)
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c5 h h24 t)
  exact c15314 h h26 _x38 h5 h25 h20 h10 h4 h12 h15 h2 _x29 h3
theorem c15326 (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p true 2 3 := fun t => c837 h h0 h2 h3 t h1 _x42
  exact c15324 h _x42 h4 _x38 _x10 _x19 _x15 _x29 _x7
theorem c15327 (_x38 : ¬ p true 3 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p false 0 2 := fun t => c15322 h t _x19 _x15 _x29 _x7
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h3 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c15325 h t _x38 _x10 _x19 _x15 _x29 _x7)
  have h15 : ¬ p false 2 4 := fun t => c690 h h8 h4 h13 h14 t h7
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c15326 h t _x38 _x10 _x19 _x15 _x29 _x7
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 0 4 := fun t => c508 h t h2 h11 h13 h18 h7
  have h20 : ¬ p false 1 4 := fun t => c524 h h4 h2 t h7 h18 h13
  have h21 : ¬ p false 2 3 := fun t => c274 h h8 h2 h11 t h14 h18
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c1481 h h1 _x7 h21 _x15 h19 h20 t _x19)
  have h24 : ¬ p true 0 5 := fun t => c15314 h t _x38 h0 h22 h16 h3 h5 h6 h9 h10 _x29 h12
  have h25 : ¬ p false 0 5 := fun t => c504 h t h2 h11 h23 h7 h18
  exact c5 h h25 h24
theorem c15328 (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c75 h t _x23 _x28 _x30 _x37 _x38
  have h1 : ¬ p true 5 6 := fun t => c787 h _x30 _x28 _x36 t _x38 _x37
  have h2 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 _x37 _x38 _x35
  have h3 : ¬ p true 1 6 := fun t => c839 h t _x30 _x37 _x38 _x35 _x36
  exact c3325 h h0 _x25 h2 _x39 _x40 _x41 _x30 h1 _x38 h3 _x28
theorem c15329 (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15322 h t _x19 _x15 _x29 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : ¬ p true 3 6 := fun t => c779 h h13 h12 h6 t h11 h3
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c15327 h t _x10 _x19 _x15 _x29 _x7)
  have h17 : ¬ p true 5 6 := fun t => c787 h h10 h12 h6 t h16 h11
  have h18 : ¬ p true 0 4 := fun t => c79 h t h1 h12 h13 h16 h11
  have h19 : ¬ p true 0 5 := fun t => c75 h t h1 h12 h10 h11 h16
  have h20 : ¬ p true 4 6 := fun t => c783 h h13 h12 h6 t h11 h16
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h24 : ¬ p true 2 5 := fun t => c15328 h t h20 h18 h16 h14 h1 h3 h6 h10 h11 h12
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h24)
  have h26 : ¬ p false 2 4 := fun t => c702 h h23 h5 h15 h8 t h25
  have h27 : ¬ p false 2 3 := fun t => c13331 h h25 t h21 h22 h5 h9 h2 h15
  have h28 : p true 2 4 := Classical.byContradiction (fun t => c13 h h26 t)
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c12 h h27 t)
  have h30 : ¬ p true 0 1 := fun t => c65 h h1 t h13 h16 h11 h28
  have h31 : ¬ p true 1 6 := fun t => c857 h t h13 h16 h11 h28 h6
  exact c3292 h h19 h4 h30 h20 h13 h14 h29 h17 h10 h16 h31
theorem c15330 (_x14 : ¬ p false 2 5) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15329 h t _x19 _x15 _x29 _x7)
  have h1 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h6 : ¬ p false 1 4 := fun t => c570 h h4 h2 _x17 h0 t h5
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h8 : ¬ p false 3 4 := fun t => c526 h h4 h7 h0 _x17 t h5
  have h9 : ¬ p false 0 2 := fun t => c15322 h t _x19 _x15 _x29 _x7
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c1476 h h9 _x7 _x14 _x15 t h6 h8 _x19)
  have h15 : ¬ p true 3 6 := fun t => c775 h h10 h12 h13 _x42 t h11
  have h16 : ¬ p false 3 6 := fun t => c528 h h14 h7 h0 _x17 t h5
  exact c18 h h16 h15
theorem c15331 (_x18 : p false 3 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15329 h t _x19 _x15 _x29 _x7)
  have h1 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h6 : ¬ p false 1 4 := fun t => c570 h h4 h2 _x17 h0 t h5
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h8 : ¬ p false 3 4 := fun t => c526 h h4 h7 h0 _x17 t h5
  have h9 : ¬ p false 0 2 := fun t => c15322 h t _x19 _x15 _x29 _x7
  have h10 : ¬ p false 0 4 := fun t => c528 h t h7 h0 _x17 _x18 h5
  have h11 : ¬ p false 2 3 := fun t => c286 h h4 h7 h0 _x14 t _x18
  exact c1481 h h9 _x7 h11 _x15 h10 h6 h8 _x19
theorem c15332 (_x42 : p true 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15329 h t _x19 _x15 _x29 _x7)
  have h1 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h6 : ¬ p false 1 4 := fun t => c570 h h4 h2 _x17 h0 t h5
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c15330 h t _x42 _x17 _x19 _x15 _x29 _x7)
  have h13 : ¬ p false 2 4 := fun t => c690 h h4 h2 _x17 h12 t h5
  have h14 : ¬ p false 3 6 := fun t => c15331 h t h12 _x17 _x19 _x15 _x29 _x7
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c753 h h9 h11 t h15 _x42 h8
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c274 h h4 h7 h10 h17 h12 t
  have h19 : ¬ p false 1 6 := fun t => c358 h h4 h2 h17 h12 h0 t
  have h20 : ¬ p false 0 4 := fun t => c12663 h h12 h13 h2 _x15 h6 h14 h17 t h0 h7 h10 h4
  exact c1827 h h20 h6 h13 _x19 h19 _x15 h14 h18
theorem c15333 (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15329 h t _x19 _x15 _x29 _x7)
  have h1 : ¬ p false 0 2 := fun t => c15322 h t _x19 _x15 _x29 _x7
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h3 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 3 4 := fun t => c526 h h7 h2 h0 _x17 t h6
  have h10 : ¬ p false 1 4 := fun t => c570 h h7 h4 _x17 h0 t h6
  have h11 : ¬ p true 5 6 := fun t => c15332 h t _x17 _x19 _x15 _x29 _x7
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c556 h t h4 h8 h0 h12 h6
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c1481 h h1 _x7 t _x15 h13 h10 h9 _x19)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c1476 h h1 _x7 t _x15 h13 h10 h9 _x19)
  exact c274 h h7 h2 h8 h14 h15 h12
theorem c15334 (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c15312 h t _x19 _x15 _x29 _x7)
  have h12 : ¬ p false 0 2 := fun t => c15322 h t _x19 _x15 _x29 _x7
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c15329 h t _x19 _x15 _x29 _x7)
  have h15 : ¬ p false 3 5 := fun t => c15333 h t _x19 _x15 _x29 _x7
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c787 h h6 h9 h2 t h16 h7
  have h18 : ¬ p true 3 6 := fun t => c781 h h6 h9 h2 t h16 h10
  have h19 : ¬ p true 0 5 := fun t => c75 h t h13 h9 h6 h7 h16
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h23 : ¬ p false 3 4 := fun t => c536 h h1 h11 h14 h20 h4 t
  have h24 : ¬ p false 0 4 := fun t => c556 h t h1 h8 h14 h20 h4
  have h25 : ¬ p false 1 4 := fun t => c582 h h22 h1 h21 h4 t h14
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c1481 h h12 _x7 t _x15 h24 h25 h23 _x19)
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c1476 h h12 _x7 t _x15 h24 h25 h23 _x19)
  exact c286 h h5 h11 h14 h27 h26 h21
theorem c15335 (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 4 := fun t => c7448 h _x10 _x15 _x14 _x3 _x1 _x12 t _x19 _x21 _x13 _x9
  have h5 : ¬ p true 0 4 := fun t => c59 h t h1 h2 h3 h0 _x37
  exact c4 h h4 h5
theorem c15336 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 1 := fun t => c506 h _x6 t _x8 _x17 _x19 _x20
  have h1 : ¬ p false 1 5 := fun t => c554 h _x6 _x3 _x8 t _x19 _x20
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p false 2 3 := fun t => c626 h _x6 _x2 t _x17 _x19 _x20
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c837 h h2 _x30 _x37 h5 h3 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c550 h _x6 _x3 _x8 t _x19 h7
  have h9 : ¬ p false 2 4 := fun t => c644 h _x3 _x2 t _x20 h7 _x17
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c15335 h t h9 h8 h7 h4 h0 h1 _x19 _x3 _x15 _x37)
  have h12 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 h11 _x19 _x20 t
  have h13 : ¬ p false 1 6 := fun t => c334 h _x6 _x2 h11 _x17 _x8 t
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : ¬ p true 4 5 := fun t => c779 h h2 _x28 h3 h14 _x37 t
  have h17 : ¬ p true 2 5 := fun t => c841 h h2 _x30 _x37 h14 h3 t
  exact c13167 h h17 h15 h10 h16 h6 h5 _x37 _x30 h3 _x28 h14
theorem c15337 (_x42 : p true 5 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c15334 h t _x15 _x29 _x7)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 1 := fun t => c506 h h3 t h6 _x17 h4 h5
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c15336 h t _x17 h4 h12 _x15 h5 h3 h0 h1 h6 h10
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c173 h h14 h8 h0 h1 t h9
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c554 h h3 h12 h6 t h4 h5
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c465 h t h14 h9 _x42 h18 h0
  have h20 : ¬ p true 2 3 := fun t => c837 h h18 h0 h1 t h9 _x42
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : ¬ p false 2 5 := fun t => c722 h h3 h21 h4 t h22 h16
  have h24 : ¬ p false 1 6 := fun t => c604 h h3 h21 h4 _x17 h6 t
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c13418 h h20 h11 h12 t _x42 h18 h19 h7 h25 h9 h14 h4 h2 _x29 _x7)
  have h27 : ¬ p false 2 4 := fun t => c738 h h3 h26 h4 t h22 h16
  exact c11952 h h24 h13 h17 h5 _x15 h7 h23 _x17 h27 h3 h26
theorem c15338 (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c550 h _x6 _x3 _x8 t _x19 _x21
  have h1 : ¬ p false 0 1 := fun t => c506 h _x6 t _x8 _x17 _x19 _x20
  have h2 : ¬ p false 1 5 := fun t => c554 h _x6 _x3 _x8 t _x19 _x20
  have h3 : ¬ p false 1 6 := fun t => c604 h _x6 _x4 _x19 _x17 _x8 t
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c7549 h h2 _x14 _x2 _x18 _x15 h3 _x4 _x19 _x21 t h0)
  exact c13427 h h4 h0 h3 _x3 _x21 h2 h1 _x15 _x19 _x2 _x20 _x6
theorem c15339 (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x38 : ¬ p true 3 5) (_x19 : p false 4 5) (_x24 : ¬ p true 0 3) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 1 4 := fun t => c550 h h2 h0 h1 t _x19 h3
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : ¬ p false 0 1 := fun t => c506 h h2 t h1 h5 _x19 _x20
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p true 3 6 := fun t => c173 h h9 h7 _x30 _x37 t h8
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c554 h h2 h0 h1 t _x19 _x20
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : ¬ p false 0 4 := fun t => c15338 h t _x14 h3 h11 _x2 h5 _x19 h0 _x15 _x20 h2 h1
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c59 h h16 h7 h13 h14 t _x37
  have h18 : ¬ p true 4 6 := fun t => c409 h h16 h7 h13 h14 h8 t
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c1754 h _x24 _x29 h17 _x38 _x27 t h18 _x42)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c13427 h h19 h4 t h0 h3 h12 h6 _x15 _x19 _x2 _x20 h2)
  have h22 : ¬ p true 0 5 := fun t => c13006 h t h5 h0 _x30 h13 h20 h8 h16 _x20 h2
  have h23 : ¬ p false 0 5 := fun t => c558 h t h0 h1 h21 _x20 _x19
  exact c5 h h23 h22
theorem c15340 (_x38 : ¬ p true 3 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c15334 h t _x15 _x29 _x7)
  have h7 : ¬ p false 1 5 := fun t => c554 h h4 h1 h5 t h6 h3
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h13 : ¬ p false 0 1 := fun t => c506 h h4 t h5 h12 h6 h3
  have h14 : ¬ p false 0 2 := fun t => c15336 h t h12 h6 h1 _x15 h3 h4 h9 h10 h5 h11
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c15337 h t h12 _x15 _x29 _x7
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c550 h h4 h1 h5 t h6 h17
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c15339 h t h16 h14 _x38 h6 h0 _x15 h3 h2 h9 h10 _x29)
  have h20 : ¬ p false 2 4 := fun t => c690 h h4 h1 h12 h19 t h3
  have h21 : ¬ p false 2 3 := fun t => c674 h h4 h1 t h19 h6 h3
  have h22 : ¬ p false 0 5 := fun t => c11519 h h7 _x15 h21 h3 h1 h13 h18 h14 h6 h20 t
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  exact c87 h h24 h15 h23 h10 h9 h8
theorem c15341 (_x35 : p true 2 5) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c787 h _x30 _x28 _x36 t _x38 _x37
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 1 6 := fun t => c839 h t _x30 _x37 _x38 _x35 _x36
  have h3 : ¬ p true 0 4 := fun t => c31 h t _x22 _x28 _x35 _x38 _x37
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  exact c560 h h5 _x3 _x8 h4 h1 _x19
theorem c15342 (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15334 h t _x15 _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c15340 h t _x15 _x29 _x7)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 2 5 := fun t => c15341 h t h12 h11 h2 h1 h10 h9 h8 h7 h6
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c674 h h5 h1 t h14 h2 h4
  have h16 : ¬ p true 5 6 := fun t => c787 h h9 h6 h10 t h11 h8
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c550 h h5 h1 h7 t h2 h17
  have h19 : ¬ p false 1 5 := fun t => c554 h h5 h1 h7 t h2 h4
  have h20 : ¬ p false 3 5 := fun t => c15336 h _x2 t h2 h1 _x15 h4 h5 h9 h8 h7 h6
  have h21 : ¬ p false 3 6 := fun t => c652 h h1 _x2 h14 h2 h4 t
  have h22 : ¬ p false 3 4 := fun t => c656 h h1 _x2 h14 h17 h4 t
  exact c1232 h _x1 _x7 h18 h19 h15 h22 h20 h21
theorem c15343 (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c15340 h t _x15 _x29 _x7)
  have h5 : ¬ p true 5 6 := fun t => c787 h h2 h0 h1 t h4 h3
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h9)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c15334 h t _x15 _x29 _x7)
  have h14 : ¬ p false 1 5 := fun t => c554 h h11 h8 h12 t h13 h10
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h17 : ¬ p true 2 5 := fun t => c15341 h t h16 h4 h13 h8 h1 h2 h3 h12 h0
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c674 h h11 h8 t h18 h13 h10
  have h20 : ¬ p false 0 2 := fun t => c15342 h t _x1 _x15 _x29 _x7
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h23 : ¬ p true 0 4 := fun t => c89 h t h22 h21 h4 h15 h2
  have h24 : ¬ p true 3 6 := fun t => c173 h h22 h16 h2 h3 t h1
  have h25 : ¬ p true 2 4 := fun t => c65 h h22 h16 h15 h4 h3 t
  have h26 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h27 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h24)
  have h28 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  exact c704 h h26 h8 h27 h6 h18 h28
theorem c15344 (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) (_x10 : ¬ p false 1 5) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c787 h _x30 _x28 _x36 t _x38 _x37
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 1 6 := fun t => c839 h t _x30 _x37 _x38 h3 _x36
  have h5 : ¬ p true 3 6 := fun t => c841 h h2 _x30 _x37 t _x36 h3
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h8 : ¬ p false 0 5 := fun t => c558 h t _x3 _x8 h6 _x20 _x19
  have h9 : ¬ p false 0 4 := fun t => c560 h t _x3 _x8 h6 h1 _x19
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c1786 h h9 _x9 t _x16 h8 _x10 _x14 _x17)
  have h12 : ¬ p true 0 2 := fun t => c75 h h10 t _x28 _x30 _x37 _x38
  have h13 : ¬ p false 0 2 := fun t => c164 h t _x1 _x8 h7 _x20 h11
  exact c2 h h13 h12
theorem c15345 (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15343 h t _x15 _x29 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c15340 h t _x15 _x29 _x7)
  have h9 : ¬ p true 5 6 := fun t => c787 h h6 h4 h5 t h8 h7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h12 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c15334 h t _x15 _x29 _x7)
  have h15 : ¬ p false 1 5 := fun t => c554 h h2 h13 h0 t h14 h11
  have h16 : ¬ p false 1 4 := fun t => c550 h h2 h13 h0 t h14 h10
  have h17 : ¬ p false 3 5 := fun t => c506 h h2 h3 h0 t h14 h11
  have h18 : ¬ p false 3 4 := fun t => c502 h h2 h3 h0 t h14 h10
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c15344 h t h18 h17 h3 h16 h8 h15 h14 h13 h5 h11 h6 h7 h0 h4)
  have h20 : ¬ p false 2 3 := fun t => c274 h h2 h3 h0 t h19 h10
  have h21 : ¬ p false 1 6 := fun t => c424 h _x2 h3 t h11 h14 h19
  have h22 : ¬ p false 3 6 := fun t => c284 h _x2 h3 h0 t h10 h19
  exact c1212 h _x7 h16 h15 h21 h20 h18 h17 h22
theorem c15346 (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : ¬ p true 0 3 := fun t => c15293 h t _x15 _x29 _x7
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c15334 h t _x15 _x29 _x7)
  have h11 : ¬ p false 1 5 := fun t => c554 h h2 h9 h5 t h10 h1
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c15340 h t _x15 _x29 _x7)
  have h13 : ¬ p true 5 6 := fun t => c787 h h3 h6 h7 t h12 h4
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c550 h h2 h9 h5 t h10 h14
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c15343 h t _x15 _x29 _x7)
  have h17 : ¬ p false 3 5 := fun t => c506 h h2 h16 h5 t h10 h1
  have h18 : ¬ p false 3 4 := fun t => c502 h h2 h16 h5 t h10 h14
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c15344 h t h18 h17 h16 h15 h12 h11 h10 h9 h7 h1 h3 h4 h5 h6)
  have h20 : ¬ p false 2 3 := fun t => c274 h h2 h16 h5 t h19 h14
  have h21 : ¬ p false 0 2 := fun t => c15345 h t _x15 _x29 _x7
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h23 : ¬ p true 0 5 := fun t => c75 h t h22 h6 h3 h4 h12
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h25 : ¬ p false 3 6 := fun t => c510 h h24 h16 h5 t h1 h10
  have h26 : ¬ p false 1 6 := fun t => c558 h h24 h9 h5 t h1 h10
  exact c1212 h _x7 h15 h11 h26 h20 h18 h17 h25
theorem c15347 (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x2 : p false 0 2) (_x24 : ¬ p true 0 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h6 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 3 6 := fun t => c779 h h2 h11 _x36 t h9 h4
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c15295 h t h2 h13 _x2 _x1 _x19 h1 _x36 h7 h6 h8 h9 h10 h11)
  have h15 : ¬ p false 2 4 := fun t => c15296 h t h14 h2 h13 _x2 h3 h4 h1 _x36 h7 h9 h10
  have h16 : ¬ p true 0 5 := fun t => c15297 h t _x38 h14 h3 h4 _x24 _x36 h6 h8 h9 _x29 h11
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c338 h h17 _x2 h5 t h10 h0
  have h19 : ¬ p false 3 4 := fun t => c662 h h17 _x2 h5 h7 t h0
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c1276 h _x1 _x7 _x10 h18 t h15 h19 _x19)
  have h22 : ¬ p true 2 3 := fun t => c861 h h20 h2 h4 h9 t _x36
  have h23 : ¬ p false 2 3 := fun t => c726 h h17 h21 h7 h5 t h0
  exact c12 h h23 h22
theorem c15348 (_x4 : p false 0 4) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 3 := fun t => c33 h t h3 h2 h5 h1 h4
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h8)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p false 1 4 := fun t => c224 h h7 _x2 h0 h9 t h10
  have h12 : ¬ p false 1 6 := fun t => c204 h _x4 _x2 _x12 h10 t h9
  have h13 : ¬ p false 0 5 := fun t => c726 h t _x4 h9 h0 _x12 _x17
  exact c1324 h _x1 _x7 h11 h12 h13 _x14 _x19 _x21
theorem c15349 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 3 := fun t => c33 h t h3 h2 h5 h1 h4
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h8)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p false 1 4 := fun t => c224 h h7 _x2 h0 h9 t h10
  have h12 : ¬ p false 1 6 := fun t => c216 h h7 _x2 _x13 h9 t h10
  have h13 : ¬ p false 0 5 := fun t => c642 h t _x2 _x13 h9 _x18 _x17
  exact c1324 h _x1 _x7 h11 h12 h13 _x14 _x19 _x21
theorem c15350 (_x25 : p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c59 h _x25 _x22 _x31 _x35 t _x37
  have h1 : ¬ p true 4 6 := fun t => c389 h _x25 _x22 _x28 _x35 _x42 t
  have h2 : ¬ p true 1 6 := fun t => c427 h _x25 _x22 t _x42 _x35 _x34
  exact c1756 h _x24 _x29 h0 _x38 _x27 h2 _x36 h1
theorem c15351 (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x38 : ¬ p true 3 5) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 3 := fun t => c33 h t h3 h2 h5 h1 h4
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h9 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h9)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : ¬ p false 2 4 := fun t => c15349 h t _x21 _x18 h0 _x2 _x14 _x1 _x19 _x29 _x7
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c15350 h t h14 h12 _x36 _x38 h6 h5 _x31 h3 h9 h4 _x29 h2
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c4303 h h11 h4 h1 h10 h8 h0 h12 t h16 h7
  have h18 : ¬ p false 2 3 := fun t => c15348 h h16 t _x21 h0 _x2 _x14 _x1 _x19 _x29 _x7
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  exact c23 h h19 h3 h2 h20 h4 h1
theorem c15352 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x38 : ¬ p true 3 5) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 3 := fun t => c33 h t h3 h2 h5 h1 h4
  have h7 : ¬ p true 2 6 := fun t => c15347 h t _x38 _x2 h6 _x10 _x1 _x19 _x29 _x7
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h11 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h11)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h15 : ¬ p true 2 3 := fun t => c59 h h14 h3 h9 h5 t h4
  have h16 : ¬ p true 5 6 := fun t => c15350 h h14 h0 t h7 _x38 h6 h5 h9 h3 h11 h4 _x29 h2
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c1753 h h6 _x29 h15 _x38 h11 h7 t h16)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c12275 h h6 h4 t _x14 h7 _x1 h17 _x7 _x29 h11)
  have h19 : ¬ p false 1 6 := fun t => c338 h h18 _x2 h10 t h13 h8
  have h20 : ¬ p false 3 4 := fun t => c662 h h18 _x2 h10 h12 t h8
  exact c1276 h _x1 _x7 _x10 h19 _x4 _x13 h20 _x19
theorem c15353 (_x21 : p false 5 6) (_x38 : ¬ p true 3 5) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 0 3 := fun t => c33 h t h2 h1 h4 h0 h3
  have h6 : ¬ p true 2 6 := fun t => c15347 h t _x38 _x2 h5 _x10 _x1 _x19 _x29 _x7
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h11 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h11)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p false 2 4 := fun t => c644 h h8 _x2 t h12 _x21 h7
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c15352 h t h14 _x38 _x2 _x14 _x10 _x1 _x19 _x29 _x7)
  have h16 : ¬ p false 2 3 := fun t => c628 h h15 _x2 t h7 _x21 h12
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c23 h t h2 h1 h17 h3 h0
  have h19 : ¬ p true 0 2 := fun t => c69 h t h2 h9 h0 h3 h17
  have h20 : ¬ p true 0 4 := fun t => c59 h t h2 h9 h4 h17 h3
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h22 : ¬ p false 1 6 := fun t => c338 h h21 _x2 h10 t h13 h7
  have h23 : ¬ p true 5 6 := fun t => c4303 h h13 h3 h0 h12 h10 h7 t h21 h15 h8
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : ¬ p true 3 6 := fun t => c771 h h24 h1 h4 h0 h3 t
  have h26 : ¬ p true 4 6 := fun t => c851 h h24 h9 h4 h17 h3 t
  exact c1137 h h19 h5 h20 h18 h6 h25 h26 h23
theorem c15354 (_x38 : ¬ p true 3 5) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 0 3 := fun t => c33 h t h2 h1 h4 h0 h3
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : ¬ p true 2 6 := fun t => c15347 h t _x38 _x2 h5 _x10 _x1 _x19 _x29 _x7
  have h9 : ¬ p false 5 6 := fun t => c15353 h t _x38 _x2 _x14 _x10 _x1 _x19 _x29 _x7
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p false 3 6 := fun t => c15351 h h9 t h8 _x38 _x2 _x14 h6 _x1 _x19 _x29 _x7
  have h12 : ¬ p true 3 6 := fun t => c775 h h7 h1 h4 h10 t h3
  exact c18 h h11 h12
theorem c15355 (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 3 := fun t => c33 h t h3 h2 h5 h1 h4
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h9 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h9)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p false 2 3 := fun t => c15348 h _x4 t _x21 _x17 _x2 _x14 _x1 _x19 _x29 _x7
  have h13 : ¬ p false 0 5 := fun t => c4303 h h11 h4 h1 h10 h8 _x17 h0 t _x4 h7
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  exact c23 h h15 h3 h2 h14 h4 h1
theorem c15356 (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c15354 h t _x2 _x14 _x10 _x1 _x19 _x29 _x7)
  have h5 : ¬ p true 0 4 := fun t => c31 h t h1 h2 h0 h4 h3
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : ¬ p true 0 2 := fun t => c53 h t h1 h7 h3 h4 h0
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 0 3 := fun t => c33 h t h1 h2 h0 h10 h3
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h13)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : ¬ p false 1 4 := fun t => c224 h h12 _x2 h9 h14 t h15
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h18 : ¬ p true 2 6 := fun t => c787 h h7 h2 t h17 h4 h3
  have h19 : ¬ p true 3 6 := fun t => c775 h h7 h2 h0 h17 t h3
  have h20 : ¬ p false 3 5 := fun t => c15355 h t _x21 h6 _x2 _x14 _x1 _x19 _x29 _x7
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1322 h _x1 _x7 h16 t _x14 h20 _x19 _x21)
  have h22 : ¬ p false 2 4 := fun t => c232 h h6 h12 h15 h21 h9 t
  have h23 : ¬ p false 2 3 := fun t => c204 h h6 _x2 t h15 h21 h14
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h25 : ¬ p true 4 6 := fun t => c12084 h h0 h23 h6 h20 _x10 _x1 t _x7 h15 h13
  have h26 : ¬ p true 0 5 := fun t => c27 h t h1 h2 h24 h3 h4
  have h27 : ¬ p true 1 6 := fun t => c755 h t h2 h24 h3 h4 h17
  exact c1141 h h8 h11 h5 h26 h27 h18 h19 h25
theorem c15357 (_x17 : p false 3 5) (_x21 : p false 5 6) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 4 := fun t => c31 h t _x22 _x28 _x35 _x38 _x37
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c33 h t _x22 _x28 _x35 _x40 _x37
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c644 h h3 _x2 t _x20 _x21 _x17
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c27 h t _x22 _x28 h5 _x37 _x38
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c338 h h7 _x2 _x15 t _x8 _x17
  have h9 : ¬ p true 5 6 := fun t => c4303 h _x8 _x37 _x40 _x20 _x15 _x17 t h7 h1 h3
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : ¬ p true 3 6 := fun t => c759 h h10 _x28 h5 _x40 _x38 t
  have h12 : ¬ p true 2 6 := fun t => c857 h h10 _x31 _x38 _x37 h5 t
  have h13 : ¬ p true 4 6 := fun t => c767 h h10 _x28 _x35 _x38 _x37 t
  exact c1137 h _x23 h2 h0 h6 h12 h11 h13 h9
theorem c15358 (_x12 : p false 2 3) (_x18 : p false 3 6) (_x42 : p true 5 6) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c13352 h _x18 _x12 _x15 t _x20 _x2 _x4 _x3 _x21
  have h1 : ¬ p false 1 6 := fun t => c204 h _x4 _x2 _x12 _x8 t _x20
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c755 h h3 _x28 h2 _x37 _x38 _x42
theorem c15359 (_x42 : p true 5 6) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h9 : ¬ p true 0 2 := fun t => c53 h t h6 h8 h2 _x38 _x35
  have h10 : ¬ p false 3 5 := fun t => c15357 h t _x21 h9 _x38 _x2 _x35 h7 h6 _x40 h5 h4 h2 h1 h0
  have h11 : ¬ p true 0 4 := fun t => c31 h t h6 h0 _x35 _x38 h2
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p true 0 3 := fun t => c33 h t h6 h0 _x35 _x40 h2
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p true 2 6 := fun t => c787 h h8 h0 t _x42 _x38 h2
  have h16 : ¬ p true 3 6 := fun t => c775 h h8 h0 _x35 _x42 t h2
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c15358 h t h17 _x42 _x21 h12 _x38 _x2 h14 h5 h4 h2 h1 h0
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c12084 h _x35 h18 h12 h10 _x10 _x1 t _x7 h1 h3
  have h21 : ¬ p true 0 5 := fun t => c23 h t h6 h0 h19 h2 _x40
  have h22 : ¬ p true 1 6 := fun t => c835 h t h8 h2 h19 _x35 _x42
  exact c1141 h h9 h13 h11 h21 h22 h15 h16 h20
theorem c15360 (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 0 4 := fun t => c31 h t h0 _x28 _x35 _x38 _x37
  have h2 : ¬ p true 0 2 := fun t => c53 h t h0 _x30 _x37 _x38 _x35
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 0 3 := fun t => c33 h t h0 _x28 _x35 h3 _x37
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c779 h _x31 _x28 _x36 t _x37 h3
  have h7 : ¬ p true 4 6 := fun t => c783 h _x31 _x28 _x36 t _x37 _x38
  have h8 : ¬ p true 1 6 := fun t => c839 h t _x30 _x37 _x38 _x35 _x36
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c1138 h h2 h4 h1 t h8 h6 h7 _x42)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c15295 h t _x31 h9 _x2 _x1 _x19 h5 _x36 _x20 _x27 _x30 _x37 _x8 _x28)
  exact c27 h h10 h0 _x28 h11 _x37 _x38
theorem c15361 (_x12 : p false 2 3) (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 4 := fun t => c31 h t _x22 _x28 _x35 _x38 _x37
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c33 h t _x22 _x28 _x35 _x40 _x37
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c13352 h _x18 _x12 _x15 t _x20 _x2 h1 h3 _x21
  have h5 : ¬ p false 1 6 := fun t => c204 h h1 _x2 _x12 _x8 t _x20
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : ¬ p true 0 5 := fun t => c27 h t _x22 _x28 h6 _x37 _x38
  have h9 : ¬ p true 3 6 := fun t => c759 h h7 _x28 h6 _x40 _x38 t
  have h10 : ¬ p true 4 6 := fun t => c767 h h7 _x28 _x35 _x38 _x37 t
  exact c1137 h _x23 h2 h0 h8 _x36 h9 h10 _x42
theorem c15362 (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x35 : p true 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p true 0 3 := fun t => c33 h t h2 h1 _x35 _x40 h3
  have h5 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p true 4 6 := fun t => c12084 h _x35 _x12 h0 _x17 _x10 _x1 t _x7 h6 h5
  have h9 : ¬ p true 0 5 := fun t => c23 h t h2 h1 h7 h3 _x40
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c1137 h _x23 h4 _x25 h9 _x36 t h8 _x42)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c1139 h _x23 h4 _x25 h9 t _x36 h8 _x42)
  exact c771 h h11 h1 _x35 _x40 h3 h10
theorem c15363 (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h5 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c15354 h t _x2 _x14 _x10 _x1 _x19 _x29 _x7)
  have h12 : ¬ p true 0 2 := fun t => c53 h t h2 h7 h8 h11 h0
  have h13 : ¬ p true 0 4 := fun t => c31 h t h2 h10 h0 h11 h8
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c15356 h t _x2 _x14 _x10 _x1 _x19 _x29 _x7)
  have h16 : ¬ p false 3 5 := fun t => c15357 h t h15 h12 h11 _x2 h0 h1 h2 h3 h4 h6 h8 h9 h10
  have h17 : ¬ p true 5 6 := fun t => c15359 h t h15 h11 _x2 h0 _x10 _x1 h3 _x29 _x7
  have h18 : ¬ p true 2 6 := fun t => c15360 h t h17 h11 _x2 h0 h1 _x1 _x19 h6 h5 h7 h8 h9 h10
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c15362 h t h18 h17 h16 h13 h12 h0 _x10 _x1 h3 _x29 _x7)
  have h20 : ¬ p false 1 6 := fun t => c204 h h14 _x2 h19 h9 t h6
  have h21 : ¬ p false 3 6 := fun t => c15361 h h19 t h18 h17 h15 h12 h11 _x2 h0 h2 h3 h4 h6 h8 h9 h10
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  exact c771 h h22 h10 h0 h3 h8 h23
theorem c15364 (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p true 3 5 := fun t => c53 h _x23 _x22 h1 h2 t _x35
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 0 3 := fun t => c33 h t _x22 h4 _x35 _x40 h2
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h8 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : ¬ p true 2 6 := fun t => c401 h _x23 _x22 h1 _x40 h12 t
  have h14 : ¬ p true 3 6 := fun t => c775 h h1 h4 _x35 h12 t h2
  have h15 : ¬ p true 4 6 := fun t => c405 h _x23 _x22 h1 t h12 _x35
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c1756 h h5 _x29 _x33 h3 h8 t h13 h15)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h18 : ¬ p true 0 4 := fun t => c441 h t _x23 h4 h16 h12 _x40
  have h19 : ¬ p true 2 4 := fun t => c429 h _x23 _x22 h16 h12 _x40 t
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h22 : ¬ p false 1 4 := fun t => c252 h h10 h20 t h11 h0 h7
  exact c9900 h _x7 h7 _x21 h21 h20 h0 _x23 h22 h6 h17 _x40 h9
theorem c15365 (_x42 : p true 5 6) (_x21 : p false 5 6) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 2 6 := fun t => c401 h _x23 _x22 _x30 _x40 _x42 t
  have h4 : ¬ p true 4 6 := fun t => c405 h _x23 _x22 _x30 t _x42 _x35
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c1756 h _x24 _x29 _x33 _x38 _x27 t h3 h4)
  have h6 : ¬ p true 0 4 := fun t => c441 h t _x23 _x28 h5 _x42 _x40
  have h7 : ¬ p true 2 4 := fun t => c429 h _x23 _x22 h5 _x42 _x40 t
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  exact c706 h h2 h8 h9 h1 h0 _x21
theorem c15366 (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c53 h _x23 _x22 _x30 _x37 t _x35
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c69 h _x23 _x22 _x31 _x40 _x37 t
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c33 h t _x22 _x28 _x35 _x40 _x37
  have h5 : ¬ p true 4 6 := fun t => c413 h _x23 _x22 _x31 _x40 t _x36
  have h6 : ¬ p true 0 5 := fun t => c15307 h t h5 h2 _x42 _x23 _x40 h4 _x36 _x27 _x30 _x37 _x29 _x28
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c1754 h h4 _x29 h2 h0 _x27 t h5 _x42)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : ¬ p true 0 4 := fun t => c421 h t _x22 h7 _x36 _x35 _x40
  have h10 : ¬ p false 0 4 := fun t => c726 h h8 t _x20 _x15 h3 h1
  exact c4 h h10 h9
theorem c15367 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 0 3 := fun t => c33 h t h1 h8 h9 h2 h7
  have h11 : ¬ p false 0 2 := fun t => c15363 h t _x14 _x10 _x1 _x19 _x29 _x7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c69 h h12 h1 h0 h2 h7 t
  have h14 : ¬ p true 3 5 := fun t => c53 h h12 h1 h6 h7 t h9
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c15364 h t h13 h12 h9 h1 h2 _x29 _x7)
  have h16 : ¬ p true 5 6 := fun t => c15365 h t h15 h14 h13 h12 h10 h9 h1 h2 h4 h6 _x29 h8
  have h17 : ¬ p true 2 6 := fun t => c15366 h t h16 h12 h9 h0 h1 h2 h3 h5 h4 h6 h7 _x29 h8
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c1753 h h10 _x29 h13 h14 h4 h17 t h16)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c1755 h h10 _x29 h13 h14 h4 t h17 h16)
  exact c425 h h12 h1 h19 h18 h2 h9
theorem c15368 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h3 : ¬ p false 3 4 := fun t => c646 h h1 _x2 _x14 _x17 t h2
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h5 : ¬ p false 2 4 := fun t => c690 h h1 _x3 _x17 _x14 t h2
  exact c12015 h _x2 _x10 h3 h4 _x1 h2 _x14 _x7 _x3 _x17 h5 h1
theorem c15369 (_x4 : p false 0 4) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 _x14 _x17 t _x20
  have h1 : ¬ p false 2 3 := fun t => c628 h _x4 _x2 t _x17 _x21 _x20
  exact c1235 h _x1 _x7 _x9 _x10 _x3 h1 _x16 h0
theorem c15370 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c15367 h t _x10 _x1 _x19 _x29 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h5 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 1 6 := fun t => c334 h h7 _x2 h0 _x17 h10 t
  have h13 : ¬ p false 1 4 := fun t => c812 h t h10 _x17 h0 h4 h6
  have h14 : ¬ p false 3 4 := fun t => c646 h h7 _x2 h0 _x17 t h6
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h16 : ¬ p false 0 3 := fun t => c15368 h t _x17 _x2 h0 _x10 _x1 _x29 _x7
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c33 h h17 h2 h11 t h3 h9
  have h19 : ¬ p true 0 2 := fun t => c81 h h17 t h11 h1 h3 h9
  have h20 : ¬ p true 5 6 := fun t => c549 h h17 h2 h15 t h3 h9
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : ¬ p false 0 4 := fun t => c15369 h t h21 h16 h14 h13 _x17 _x2 h0 _x10 _x1 h6 _x7
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c1276 h _x1 _x7 _x10 h12 h22 t h14 _x19)
  have h25 : ¬ p true 2 3 := fun t => c117 h h23 h17 t h11 h1 h3
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h25)
  have h27 : ¬ p false 0 5 := fun t => c734 h h7 t _x17 h26 h24 h6
  have h28 : p true 0 5 := Classical.byContradiction (fun t => c5 h h27 t)
  have h29 : ¬ p true 2 4 := fun t => c125 h h28 h17 h9 t h11 h1
  exact c7758 h h25 h5 h8 h3 h1 h9 h19 h20 h18 h28 h17 h29
theorem c15371 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 2 4 := fun t => c29 h _x24 h2 h9 t _x40 h0
  have h11 : ¬ p true 2 5 := fun t => c33 h _x24 h2 h9 t _x40 h7
  have h12 : ¬ p true 0 2 := fun t => c81 h _x24 t h9 h1 _x40 h7
  have h13 : ¬ p true 1 6 := fun t => c549 h _x24 h2 t _x42 _x40 h7
  have h14 : ¬ p true 4 6 := fun t => c537 h _x24 h2 h1 _x42 t h7
  have h15 : ¬ p true 3 6 := fun t => c521 h _x24 h2 h6 _x40 _x42 t
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c1596 h h12 t h10 h11 h3 h13 h15 h14)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h20 : ¬ p false 1 4 := fun t => c210 h h5 _x2 h16 t h8 h19
  have h21 : ¬ p false 3 4 := fun t => c214 h h5 _x2 h16 t h8 h17
  have h22 : ¬ p false 0 3 := fun t => c216 h t _x2 h16 h4 h17 h8
  have h23 : ¬ p true 0 4 := fun t => c117 h t _x24 h18 h9 h1 _x40
  have h24 : ¬ p true 0 5 := fun t => c115 h t _x24 h18 h9 h6 _x40
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c1236 h _x1 _x7 h20 _x10 h22 t h21 _x17)
  have h26 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  exact c728 h h27 h26 h4 h19 h25 _x14
theorem c15372 (_x32 : p true 1 6) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p true 2 6 := fun t => c787 h h1 h0 t _x42 _x38 h2
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h5 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : ¬ p true 2 3 := fun t => c743 h _x32 h0 t h2 _x40 _x42
  have h9 : ¬ p true 2 4 := fun t => c755 h _x32 h0 t h2 _x38 _x42
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : ¬ p false 3 6 := fun t => c5367 h _x9 t h10 _x7 _x21 _x4 _x3 h4 h11 h6 h7
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c775 h h1 h0 t _x42 h13 h2
  exact c3283 h h5 h8 h13 h9 _x31 _x38 h2 h3 _x32 _x42 _x40 h1 h14
theorem c15373 (_x11 : p false 1 6) (_x3 : p false 0 3) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c216 h _x3 _x2 t _x20 _x11 _x8
  have h1 : ¬ p false 0 5 := fun t => c352 h t _x3 _x8 _x11 _x15 _x14
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  exact c27 h h3 _x22 _x28 h2 _x37 _x38
theorem c15374 (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 3 := fun t => c15371 h t _x42 _x17 _x2 _x14 _x10 _x1 _x40 _x29 _x7
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c224 h h10 _x2 h3 h5 t h7
  have h12 : ¬ p false 1 6 := fun t => c15373 h t h10 h0 _x2 _x14 h2 h3 h5 h6 h7 h8
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c743 h h13 h8 t h6 _x40 _x42
  have h15 : ¬ p true 0 4 := fun t => c547 h t h2 h13 _x42 h0 h6
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : ¬ p false 5 6 := fun t => c676 h h17 h10 h16 _x14 t h5
  exact c15372 h h13 h17 h18 h11 h10 _x42 h0 h1 _x40 _x29 _x7
theorem c15375 (_x3 : p false 0 3) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h1 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 h0 h2 t h3
  have h5 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 _x14 _x21 h2 t
  have h6 : ¬ p false 3 6 := fun t => c704 h _x4 _x3 t _x21 _x14 _x13
  have h7 : ¬ p false 2 3 := fun t => c676 h _x4 _x3 t _x14 _x21 h2
  exact c1232 h _x1 _x7 h4 _x10 h7 h5 _x17 h6
theorem c15376 (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c81 h _x24 t _x28 _x31 _x40 _x37
  have h1 : ¬ p true 2 3 := fun t => c115 h _x26 _x24 t _x28 _x30 _x40
  exact c7758 h h1 _x27 _x30 _x40 _x31 _x37 h0 _x42 _x35 _x26 _x24 _x34
theorem c15377 (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 4 := fun t => c202 h h2 _x2 _x12 h3 t h1
  have h5 : ¬ p false 1 6 := fun t => c256 h h2 _x4 _x13 _x12 h3 t
  have h6 : ¬ p false 3 4 := fun t => c714 h h2 _x4 t _x12 _x14 _x21
  have h7 : ¬ p false 3 6 := fun t => c708 h _x5 _x4 _x13 _x12 t _x21
  exact c1213 h _x7 h4 _x10 h5 _x3 h6 _x17 h7
theorem c15378 (_x4 : p false 0 4) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c15367 h t _x10 _x1 _x19 _x29 _x7)
  have h7 : ¬ p false 3 5 := fun t => c15370 h t _x2 _x10 _x1 _x19 _x29 _x7
  have h8 : ¬ p true 5 6 := fun t => c15374 h t h7 _x2 h6 _x10 _x1 h4 _x29 _x7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 2 4 := fun t => c29 h _x24 h10 h0 t h4 h9
  have h12 : ¬ p true 2 5 := fun t => c33 h _x24 h10 h0 t h4 h1
  have h13 : ¬ p true 0 5 := fun t => c15376 h t h12 h11 _x24 h8 h5 h4 h3 h2 h1 h0
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h20 : ¬ p false 0 3 := fun t => c15375 h t _x4 h15 h16 h7 _x2 h6 _x10 _x1 _x29 _x7
  have h21 : ¬ p false 2 3 := fun t => c15377 h t h20 _x4 h14 h15 h16 h7 _x2 h6 _x10 _x29 _x7
  have h22 : ¬ p false 3 4 := fun t => c12716 h _x19 _x1 _x4 h21 h6 _x2 t h17 _x7 h19 h18
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c1226 h _x1 _x7 _x10 t h20 h21 h22 h7)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c1236 h _x1 _x7 t _x10 h20 h21 h22 h7)
  exact c456 h _x4 _x2 h6 h16 h23 h24
theorem c15379 (_x24 : p true 0 3) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c15367 h t _x10 _x1 _x19 _x29 _x7)
  have h2 : ¬ p false 3 5 := fun t => c15370 h t _x2 _x10 _x1 _x19 _x29 _x7
  have h3 : ¬ p true 5 6 := fun t => c15374 h t h2 _x2 h1 _x10 _x1 h0 _x29 _x7
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 2 4 := fun t => c29 h _x24 h6 h12 t h0 h4
  have h14 : ¬ p true 2 5 := fun t => c33 h _x24 h6 h12 t h0 h10
  have h15 : ¬ p true 0 2 := fun t => c81 h _x24 t h12 h5 h0 h10
  have h16 : ¬ p true 0 5 := fun t => c15376 h t h14 h13 _x24 h3 h5 h0 h7 h9 h10 h12
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c15378 h t _x24 _x2 _x10 _x1 _x19 _x29 _x7
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 2 3 := fun t => c25 h h19 h6 h12 t h4 h0
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c376 h h8 h17 h1 h21 h11 t
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : ¬ p true 4 6 := fun t => c545 h _x24 h6 h23 t h0 h4
  have h25 : ¬ p true 3 6 := fun t => c541 h h19 h6 h23 t h4 h0
  exact c1593 h h15 h20 h13 h14 h7 h25 h24 h3
theorem c15380 (_x4 : p false 0 4) (_x24 : ¬ p true 0 3) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h9 : ¬ p false 1 6 := fun t => c15373 h t h8 h7 _x2 _x14 h6 h5 h4 h2 h1 h0
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c15374 h t _x17 _x2 _x14 _x10 _x1 _x40 _x29 _x7
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : ¬ p false 2 4 := fun t => c15375 h h8 _x4 t h12 _x17 _x2 _x14 _x10 _x1 _x29 _x7
  have h15 : ¬ p false 2 3 := fun t => c676 h _x4 h8 t _x14 h12 h4
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : ¬ p true 4 6 := fun t => c12708 h t _x1 _x40 _x10 _x4 h15 _x17 _x7 h1 h3
  have h19 : ¬ p true 0 2 := fun t => c65 h t h6 h13 h7 h2 h16
  have h20 : ¬ p true 0 5 := fun t => c27 h t h6 h0 h16 h2 h7
  have h21 : ¬ p true 3 6 := fun t => c759 h h10 h0 h16 _x40 h7 t
  have h22 : ¬ p true 2 6 := fun t => c857 h h10 h13 h7 h2 h16 t
  have h23 : ¬ p true 0 4 := fun t => c25 h t h6 h0 h17 h7 _x40
  exact c1137 h h19 _x24 h23 h20 h22 h21 h18 h11
theorem c15381 (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c15367 h t _x10 _x1 _x19 _x29 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h5 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 3 5 := fun t => c15370 h t _x2 _x10 _x1 _x19 _x29 _x7
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c15374 h t h11 _x2 h0 _x10 _x1 h3 _x29 _x7
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 0 3 := fun t => c15379 h t _x2 _x10 _x1 _x19 _x29 _x7
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c15373 h t h16 h12 _x2 h0 h2 h4 h6 h8 h9 h10
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p false 0 4 := fun t => c15380 h t h15 h11 _x2 h0 _x10 _x1 h3 _x29 _x7
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 0 2 := fun t => c79 h h20 t h10 h1 h12 h8
  have h22 : ¬ p true 2 5 := fun t => c31 h h20 h2 h10 t h12 h8
  have h23 : ¬ p true 2 3 := fun t => c25 h h20 h2 h10 t h12 h3
  have h24 : ¬ p true 3 6 := fun t => c541 h h20 h2 h18 t h12 h3
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h26 : ¬ p false 0 5 := fun t => c13350 h h7 h25 _x10 h16 h0 _x1 h6 t h14
  have h27 : p true 0 5 := Classical.byContradiction (fun t => c5 h h26 t)
  have h28 : ¬ p true 4 6 := fun t => c543 h h27 h2 h18 t h8 h12
  have h29 : ¬ p true 2 4 := fun t => c27 h h27 h2 h10 t h8 h12
  exact c1593 h h21 h23 h29 h22 h5 h24 h28 h13
theorem c15382 (_x42 : p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c401 h _x23 _x22 _x30 _x40 _x42 t
  have h1 : ¬ p true 1 6 := fun t => c429 h _x23 _x22 t _x42 _x40 _x34
  have h2 : ¬ p true 4 6 := fun t => c437 h _x25 _x23 _x28 _x31 _x42 t
  exact c1756 h _x24 _x29 _x33 _x38 _x27 h1 h0 h2
theorem c15383 (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 2 3 := fun t => c69 h _x23 h0 h1 _x40 _x37 t
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c81 h t _x23 _x28 h1 _x40 _x37
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : ¬ p false 0 4 := fun t => c9913 h t _x14 h3 _x23 _x30 h5 h0 h7 _x40 _x20
  have h9 : ¬ p false 2 4 := fun t => c690 h h6 h5 h7 _x14 t _x20
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : ¬ p true 5 6 := fun t => c15382 h t h11 h10 _x38 h2 h4 _x23 h1 h0 _x40 _x27 _x30 _x29 _x28
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c13350 h h6 h3 _x10 h5 _x14 _x1 _x20 t h13
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c15297 h h15 _x38 h11 h0 _x40 h4 t _x27 _x30 _x37 _x29 _x28
  have h17 : ¬ p true 4 6 := fun t => c12199 h _x23 _x40 h12 _x37 h15 h2 h16 h10 h1 t _x28 _x29 _x27
  exact c5048 h h2 _x38 h17 _x27 h12 h15 _x23 h11 _x40 h1 _x28 h16
theorem c15384 (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c15367 h t _x10 _x1 _x19 _x29 _x7)
  have h9 : ¬ p false 0 2 := fun t => c15381 h t _x10 _x1 _x19 _x29 _x7
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c81 h t h10 h6 h7 h1 h5
  have h12 : ¬ p true 2 3 := fun t => c69 h h10 h0 h7 h1 h5 t
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c15383 h t h10 h8 _x10 _x1 h1 h3 h2 h4 h5 _x29 h6)
  have h16 : ¬ p true 2 5 := fun t => c53 h h10 h0 h4 h5 h15 t
  have h17 : ¬ p true 2 4 := fun t => c65 h h10 h0 h7 h15 h5 t
  have h18 : ¬ p true 0 5 := fun t => c75 h t h10 h6 h4 h5 h15
  have h19 : ¬ p true 0 4 := fun t => c79 h t h10 h6 h7 h15 h5
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c937 h h11 h19 h18 h2 h12 h17 h16 t)
  have h23 : ¬ p false 5 6 := fun t => c672 h h21 h13 h14 h20 h3 t
  have h24 : ¬ p true 5 6 := fun t => c787 h h4 h6 h22 t h15 h5
  exact c21 h h23 h24
theorem c15385 (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 0 3 := fun t => c33 h t h2 h1 h4 h0 h3
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15384 h t _x1 _x19 _x29 _x7)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h9 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h9)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p false 5 6 := fun t => c344 h h6 _x2 h8 t h7 h12
  have h14 : ¬ p false 1 4 := fun t => c224 h h6 _x2 h8 h10 t h12
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : ¬ p true 3 6 := fun t => c775 h h11 h1 h4 h15 t h3
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c342 h t _x2 h8 h17 h12 h7
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c1324 h _x1 _x7 h14 t h18 _x14 _x19 h13)
  have h21 : ¬ p false 3 5 := fun t => c340 h h6 _x2 h8 h20 h7 t
  have h22 : ¬ p false 2 4 := fun t => c216 h h6 _x2 t h10 h20 h12
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  exact c27 h h19 h2 h1 h24 h3 h23
theorem c15386 (_x5 : p false 0 5) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h1 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 2 3 := fun t => c372 h h3 _x5 _x10 h4 t h0
  have h6 : ¬ p false 3 4 := fun t => c610 h h3 _x5 _x10 h4 t h2
  have h7 : ¬ p false 0 4 := fun t => c608 h _x5 t h2 _x18 h4 _x10
  exact c1486 h _x2 _x7 h5 _x14 h7 _x9 h6 _x19
theorem c15387 (_x42 : p true 5 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15384 h t _x1 _x19 _x29 _x7)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 3 := fun t => c33 h t h3 h2 h5 h1 h4
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h8)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h12 : ¬ p false 0 2 := fun t => c15385 h t _x14 _x1 _x19 _x29 _x7
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c53 h h13 h3 h11 h4 t h5
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c570 h h9 h7 h15 h0 t h10
  have h17 : ¬ p true 3 6 := fun t => c775 h h11 h2 h5 _x42 t h4
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c15386 h t h18 h16 h12 _x14 h0 _x19 _x29 _x7
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c23 h h20 h3 h2 t h4 h1
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c15364 h t h21 h13 h5 h3 h1 _x29 _x7)
  exact c15365 h _x42 h22 h14 h21 h13 h6 h5 h3 h1 h8 h11 _x29 h2
theorem c15388 (_x12 : p false 2 3) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 0 3 := fun t => c33 h t h2 h1 h4 _x40 h3
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h7 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p false 2 4 := fun t => c792 h _x10 h11 _x12 t h8 h0
  have h13 : ¬ p false 0 5 := fun t => c372 h h9 t _x10 h11 _x12 h6
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h16 : ¬ p true 2 6 := fun t => c15297 h h15 _x38 h14 h2 _x40 h5 t h7 h10 h3 _x29 h1
  have h17 : ¬ p true 2 3 := fun t => c23 h h15 h2 h1 t h3 _x40
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c1753 h h5 _x29 h17 _x38 h7 h16 t _x42)
  exact c12275 h h5 h3 h13 _x14 h16 _x1 h18 _x7 _x29 h7
theorem c15389 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15384 h t _x1 _x19 _x29 _x7)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 0 3 := fun t => c33 h t h1 h9 h10 h2 h7
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c15385 h t _x14 _x1 _x19 _x29 _x7
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c53 h h14 h1 h6 h7 t h10
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c570 h h5 h12 h16 h0 t h4
  have h18 : ¬ p true 5 6 := fun t => c15387 h t _x14 _x1 _x19 _x29 _x7
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 0 4 := fun t => c556 h t h12 h8 h0 h19 h4
  have h21 : ¬ p false 2 3 := fun t => c15388 h t h18 h15 _x14 h0 _x1 h2 _x29 _x7
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c1486 h h13 _x7 h21 _x14 h20 h17 t _x19)
  have h24 : ¬ p true 0 5 := fun t => c23 h t h1 h9 h22 h7 h2
  have h25 : ¬ p false 0 5 := fun t => c610 h h5 t h0 h8 h23 h4
  exact c5 h h25 h24
theorem c15390 (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15384 h t _x1 _x19 _x29 _x7)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c15389 h t _x1 _x19 _x29 _x7)
  have h6 : ¬ p false 0 3 := fun t => c350 h h3 t h4 h0 h5 h1
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h9 : ¬ p false 3 4 := fun t => c808 h h0 h4 t h8 h1 h5
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p false 1 4 := fun t => c450 h h3 _x2 h5 h0 t h8
  have h15 : ¬ p false 3 6 := fun t => c330 h h3 _x2 h5 h0 h4 t
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c521 h h7 h10 h12 h11 t h16
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c322 h h3 _x2 t h4 h0 h18
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1230 h _x1 _x7 h14 t h6 h19 h9 h15)
  have h22 : ¬ p true 0 5 := fun t => c115 h t h7 h20 h13 h12 h11
  have h23 : ¬ p false 3 5 := fun t => c334 h h3 _x2 h5 t h4 h21
  have h24 : ¬ p false 0 4 := fun t => c452 h t _x2 h5 h0 h21 h8
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c1621 h h6 h19 h23 h15 h24 h14 t _x19)
  exact c448 h h25 _x2 h26 h8 h21 h0
theorem c15391 (_x42 : p true 5 6) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 0 3 := fun t => c350 h h0 t _x8 _x10 _x14 _x15
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 3 5 := fun t => c77 h h2 h4 _x28 _x30 h3 t
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c812 h t _x8 h6 _x14 _x15 _x20
  have h8 : ¬ p true 1 5 := fun t => c81 h h2 h4 _x28 t h3 _x37
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 2 5 := fun t => c33 h h2 h9 _x28 t h3 _x37
  have h11 : ¬ p false 3 4 := fun t => c808 h _x10 _x8 t _x20 _x15 _x14
  have h12 : ¬ p true 2 6 := fun t => c401 h h4 h9 _x30 h3 _x42 t
  have h13 : ¬ p true 1 6 := fun t => c549 h h2 h9 t _x42 h3 _x37
  have h14 : ¬ p true 3 6 := fun t => c521 h h2 h9 _x30 h3 _x42 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c1911 h t h8 h10 h5 _x27 h13 h12 h14)
  have h17 : ¬ p false 2 4 := fun t => c810 h h15 _x8 h6 _x14 t _x20
  have h18 : ¬ p true 2 3 := fun t => c115 h h16 h2 t _x28 _x30 h3
  have h19 : ¬ p false 2 3 := fun t => c15241 h h11 t h7 _x19 _x10 h17 _x1 _x2 _x15 h1 _x8
  exact c12 h h19 h18
theorem c15392 (_x12 : p false 2 3) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c792 h _x10 _x8 _x12 t _x20 _x21
  exact c15241 h _x16 _x12 _x9 _x19 _x10 h0 _x1 _x2 _x15 _x3 _x8
theorem c15393 (_x4 : p false 0 4) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 3 6 := fun t => c608 h _x5 _x4 h1 t h2 _x10
  have h4 : ¬ p false 1 6 := fun t => c606 h _x5 _x4 h1 t h2 _x17
  exact c1230 h _x1 _x7 _x9 h4 _x3 _x12 _x16 h3
theorem c15394 (_x13 : p false 2 4) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 4 := fun t => c812 h t h3 _x17 _x14 h2 h1
  have h5 : ¬ p false 3 4 := fun t => c808 h _x10 h3 t h1 h2 _x14
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h7 : ¬ p false 0 3 := fun t => c350 h h6 t h3 _x10 _x14 h2
  have h8 : ¬ p false 3 6 := fun t => c822 h _x10 h3 t h1 _x13 _x14
  have h9 : ¬ p false 1 6 := fun t => c810 h t h3 _x17 _x14 _x13 h1
  exact c1230 h _x1 _x7 h4 h9 h7 _x12 h5 h8
theorem c15395 (_x32 : p true 1 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c221 h _x24 _x23 t _x32 _x30 _x37
  have h1 : ¬ p true 3 6 := fun t => c199 h _x25 _x23 _x28 _x32 t _x37
  exact c10899 h h1 _x35 _x38 _x31 _x24 _x22 _x33 h0 _x34 _x27 _x26
theorem c15396 (_x39 : p true 3 6) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c169 h _x24 _x22 _x30 _x34 t _x39
  have h1 : ¬ p true 4 6 := fun t => c197 h _x24 _x23 _x28 _x30 t _x39
  exact c1910 h _x26 _x31 _x35 _x38 _x27 _x32 h0 h1
theorem c15397 (_x34 : p true 2 4) (_x25 : p true 0 4) (_x28 : p true 1 2) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c15395 h t _x34 _x25 _x26 _x33 _x38 _x31 _x23 _x35 _x24 _x22 _x27 _x30 _x37 _x28
  have h1 : ¬ p true 3 6 := fun t => c15396 h t h0 _x34 _x26 _x38 _x31 _x23 _x35 _x24 _x22 _x27 _x30 _x28
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1911 h _x26 _x31 _x35 _x38 _x27 h0 t h1)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c1909 h _x26 _x31 _x35 _x38 _x27 h0 h1 t)
  exact c153 h _x24 _x22 _x28 h2 h3 _x37
theorem c15398 (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c15384 h t _x1 _x19 _x29 _x7)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c15389 h t _x1 _x19 _x29 _x7)
  have h12 : ¬ p false 0 3 := fun t => c350 h h4 t h7 h10 h11 h1
  have h13 : ¬ p false 3 4 := fun t => c808 h h10 h7 t h3 h1 h11
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p true 2 5 := fun t => c33 h h14 h9 h8 t h0 h6
  have h16 : ¬ p false 0 2 := fun t => c15390 h t _x1 _x19 _x29 _x7
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c81 h h14 h17 h8 t h0 h6
  have h19 : ¬ p true 3 5 := fun t => c77 h h14 h17 h8 h5 h0 t
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h21 : ¬ p false 1 4 := fun t => c812 h t h7 h20 h11 h1 h3
  have h22 : ¬ p true 5 6 := fun t => c15391 h t h16 h11 h10 _x1 _x19 h1 h3 h2 h5 h6 h7 h8
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c15392 h t h23 h21 h16 h13 h12 h10 _x1 _x19 h1 h3 h7
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 0 5 := fun t => c115 h t h14 h25 h8 h5 h0
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h26)
  have h28 : ¬ p false 0 4 := fun t => c15393 h t h27 h24 h21 h20 h13 h12 h10 _x1 _x29 _x7
  have h29 : p true 0 4 := Classical.byContradiction (fun t => c4 h h28 t)
  have h30 : ¬ p false 2 4 := fun t => c15394 h t h24 h20 h11 h10 _x1 _x29 _x7
  have h31 : p true 2 4 := Classical.byContradiction (fun t => c13 h h30 t)
  exact c15397 h h31 h29 h8 h26 h25 h19 h18 h17 h15 h14 h9 h2 h5 h6
theorem c15399 (_x24 : p true 0 3) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 _x35 _x42 t _x37
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 0 1 := fun t => c33 h _x24 t _x28 _x35 _x40 _x37
  have h4 : ¬ p true 0 5 := fun t => c123 h t _x24 _x37 _x30 _x28 _x35
  have h5 : ¬ p false 1 6 := fun t => c14741 h _x31 _x40 t h1 _x15 _x34 _x24 _x37 h2 _x28
  have h6 : ¬ p true 0 4 := fun t => c15264 h _x31 _x38 h4 h0 t h3 _x40 _x24 _x27 _x37 _x29 _x28
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c994 h h3 h6 h4 _x27 _x29 t _x38 h0)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c835 h h8 _x30 _x37 h7 _x35 _x42
theorem c15400 (_x38 : ¬ p true 3 5) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 4 := fun t => c160 h _x2 _x1 h1 t _x20 _x15
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : ¬ p false 5 6 := fun t => c280 h _x2 _x1 h1 h4 t _x15
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 h3 h6 t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 h1 h8 _x20 t
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c15399 h t h10 h6 _x38 h0 h3 _x40 _x15 _x27 _x30 _x37 _x29 _x28
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c4881 h t h12 _x1 _x2
  have h14 : ¬ p false 1 4 := fun t => c224 h h12 _x2 _x15 _x20 t h1
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c1785 h h13 h14 h9 h2 t _x10 _x14 h5)
  have h17 : ¬ p false 1 6 := fun t => c338 h h16 _x2 _x15 t h1 h4
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c743 h h18 _x28 t _x37 _x40 h6
  have h20 : ¬ p true 0 2 := fun t => c441 h h15 t _x28 h18 h6 _x40
  have h21 : ¬ p true 0 5 := fun t => c477 h t h15 h10 _x28 h18 h6
  have h22 : ¬ p true 0 1 := fun t => c427 h h15 t h18 h6 h3 h10
  exact c999 h h22 h20 h21 _x27 _x29 h19 _x38 h7
theorem c15401 (_x42 : p true 5 6) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 _x35 _x42 t _x37
  have h1 : ¬ p true 2 6 := fun t => c787 h _x30 _x28 t _x42 _x38 _x37
  have h2 : ¬ p true 4 6 := fun t => c745 h _x31 _x28 _x33 _x37 t _x42
  have h3 : ¬ p true 1 6 := fun t => c835 h t _x30 _x37 _x33 _x35 _x42
  exact c3718 h _x26 _x23 _x22 _x31 h3 h0 _x30 _x33 h2 h1 _x35
theorem c15402 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 2 3 := fun t => c156 h h5 h2 h1 t h0 h4
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p false 3 6 := fun t => c164 h _x2 h2 h1 t h4 _x13
  have h15 : ¬ p true 2 6 := fun t => c15263 h _x13 _x2 h2 h9 t h4 h10 h11 h12 h1 h13
  have h16 : ¬ p false 1 4 := fun t => c396 h h8 h2 t _x13 h0 _x21
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h18 : ¬ p true 4 6 := fun t => c12498 h h16 h7 h15 h5 _x2 h12 _x10 h2 t _x7 h1 h10
  exact c7724 h h17 _x22 _x26 h7 h15 _x35 h18 _x23 h9 _x25 h13 h11
theorem c15403 (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c849 h _x31 _x30 t _x39 _x33 _x35
  exact c7724 h _x39 _x22 _x26 _x33 _x36 _x35 h0 _x23 _x40 _x25 _x28 _x30
theorem c15404 (_x24 : p true 0 3) (_x38 : p true 3 5) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 0 1 := fun t => c33 h _x24 t h9 _x35 h2 h7
  have h11 : ¬ p true 0 5 := fun t => c123 h t _x24 h7 h6 h9 _x35
  have h12 : ¬ p true 0 4 := fun t => c129 h t _x24 _x38 _x35 h9 h6
  have h13 : ¬ p true 0 2 := fun t => c101 h _x24 t _x35 h0 h6 h7
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : ¬ p false 2 3 := fun t => c156 h h14 h1 h8 t h3 h5
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c15401 h t h16 h13 h11 h10 _x38 h0 _x35 h6 h7 h9
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c15402 h t h18 h13 h12 h11 h10 _x10 _x2 _x35 _x19 _x29 _x7
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 2 6 := fun t => c15267 h _x38 h0 _x35 h10 h20 h2 _x24 t h6 h7 h9
  have h22 : ¬ p true 3 6 := fun t => c15403 h t h21 h16 h13 h12 h11 h10 h0 _x35 h2 h6 h9
  have h23 : ¬ p true 4 6 := fun t => c12497 h h22 h6 h16 h21 h14 _x2 h7 h0 h1 t h9 h8
  exact c3859 h _x24 h0 h21 h2 _x38 h20 h22 h7 h16 h6 h23 h17 h9
theorem c15405 (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x8 : p false 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1782 h _x4 _x9 _x13 _x16 _x10 _x14 t _x21)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c1785 h _x4 _x9 _x13 _x16 t _x10 _x14 _x21)
  exact c338 h h1 _x2 _x15 _x11 _x8 h0
theorem c15406 (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : ¬ p false 0 4 := fun t => c4881 h t h1 _x1 _x2
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c31 h h3 t _x28 h0 _x38 _x37
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 0 2 := fun t => c79 h h3 t _x28 h5 _x38 _x37
  have h7 : ¬ p false 1 4 := fun t => c224 h h1 _x2 _x15 _x20 t _x8
  have h8 : ¬ p false 3 4 := fun t => c160 h _x2 _x1 _x8 t _x20 _x15
  have h9 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 h0 _x42 t _x37
  have h10 : ¬ p true 2 6 := fun t => c787 h _x30 _x28 t _x42 _x38 _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 _x8 h11 _x20 t
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c755 h t _x28 h13 _x37 _x38 _x42
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c15405 h t h15 h12 h7 h2 _x10 h8 _x2 _x14 _x15 _x8)
  have h17 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 _x8 t h16 _x15
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c1786 h h2 h7 h12 h8 t _x10 _x14 h17)
  have h19 : ¬ p false 2 3 := fun t => c324 h h18 _x2 t _x8 h15 h16
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 0 5 := fun t => c4442 h h20 h6 _x24 h10 h9 _x30 h4 h14 _x28 _x42 _x38 t
  exact c15401 h _x42 h20 h6 h21 h4 _x38 h5 h0 _x30 _x37 _x28
theorem c15407 (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x16 : ¬ p false 3 4) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c154 h _x6 _x1 _x8 _x12 t _x20
  have h1 : ¬ p false 0 5 := fun t => c276 h t _x1 _x8 _x12 _x15 _x21
  exact c1786 h _x4 _x9 h0 _x16 h1 _x10 _x14 _x17
theorem c15408 (_x13 : p false 2 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h1 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 h0 h2 t h3
  have h5 : ¬ p false 3 4 := fun t => c160 h _x2 _x1 h3 t h2 h0
  have h6 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 h3 t h2 _x13
  have h7 : ¬ p false 1 6 := fun t => c216 h _x3 _x2 _x13 h2 t h3
  exact c1212 h _x7 h4 _x10 h7 _x12 h5 _x17 h6
theorem c15409 (_x39 : p true 3 6) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c781 h _x30 _x28 t _x39 _x38 _x40
  have h1 : ¬ p true 1 6 := fun t => c771 h t _x28 _x35 _x40 _x37 _x39
  have h2 : ¬ p true 4 6 := fun t => c849 h _x31 _x30 t _x39 _x33 _x35
  exact c1154 h _x22 _x23 _x24 _x26 h1 h0 h2 _x42
theorem c15410 (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c783 h _x31 _x28 _x36 t _x37 _x38
  have h1 : ¬ p true 1 6 := fun t => c839 h t _x30 _x37 _x38 _x35 _x36
  exact c1153 h _x22 _x23 _x24 _x26 h1 _x39 h0 _x42
theorem c15411 (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : ¬ p false 3 4 := fun t => c160 h _x2 h2 h1 t h4 h0
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c15400 h t _x10 _x2 _x14 h2 h7 h0 h4 h3 h9 h10 _x29 h11)
  have h14 : ¬ p true 0 3 := fun t => c15404 h t h13 _x10 _x2 h6 _x19 _x29 _x7
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c4881 h t h15 h2 _x2
  have h17 : ¬ p false 1 4 := fun t => c224 h h15 _x2 h0 h4 t h1
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : ¬ p true 0 2 := fun t => c79 h h18 t h11 h12 h13 h10
  have h20 : ¬ p true 0 1 := fun t => c31 h h18 t h11 h6 h13 h10
  have h21 : ¬ p true 5 6 := fun t => c15406 h t h14 h13 _x10 _x2 _x14 h2 h0 h4 h9 h10 h1 h11
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 3 5 := fun t => c280 h _x2 h2 h1 t h22 h0
  have h24 : ¬ p false 2 3 := fun t => c15407 h t h23 h22 h17 h16 _x10 h5 _x14 h2 h0 h4 h8 h1
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 0 5 := fun t => c141 h t h18 h10 h25 h11 h12
  have h27 : ¬ p true 3 6 := fun t => c15409 h t h26 h25 h21 h20 h19 h14 h13 h12 h6 h7 h9 h10 h11
  have h28 : ¬ p true 2 6 := fun t => c15410 h t h27 h26 h21 h20 h19 h14 h13 h12 h6 h9 h10 h11
  have h29 : ¬ p true 4 6 := fun t => c12480 h h27 h19 h21 h25 h9 h26 h28 h18 h10 h12 h2 t h1
  exact c1152 h h20 h19 h14 h26 h28 h27 h29 h21
theorem c15412 (_x17 : p false 3 5) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c280 h _x2 _x1 _x8 _x17 t _x15
  have h1 : ¬ p false 3 6 := fun t => c292 h _x2 _x1 _x10 _x17 t _x15
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  exact c775 h _x30 _x28 _x35 h2 h3 _x37
theorem c15413 (_x24 : p true 0 3) (_x38 : p true 3 5) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c33 h _x24 t _x28 _x35 _x40 _x37
  have h1 : ¬ p true 0 5 := fun t => c123 h t _x24 _x37 _x30 _x28 _x35
  have h2 : ¬ p true 0 4 := fun t => c129 h t _x24 _x38 _x35 _x28 _x30
  have h3 : ¬ p true 0 2 := fun t => c77 h _x24 t _x28 _x30 _x40 _x38
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h5 : ¬ p false 3 6 := fun t => c342 h h4 _x2 _x15 t _x8 _x10
  have h6 : ¬ p false 2 3 := fun t => c372 h _x6 h4 _x10 _x8 t _x15
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : ¬ p true 2 6 := fun t => c781 h _x30 _x28 t h7 _x38 _x40
  have h10 : ¬ p true 4 6 := fun t => c769 h _x30 _x28 _x35 _x38 h7 t
  exact c7724 h h7 h0 h1 h8 h9 _x35 h10 h3 _x40 h2 _x28 _x30
theorem c15414 (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 3 4 := fun t => c160 h _x2 h1 h9 t h5 h3
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c15411 h t _x2 _x14 _x19 _x29 _x7)
  have h13 : ¬ p false 3 5 := fun t => c15412 h t h12 _x2 h0 h1 h3 h7 h8 h9 h10
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c15413 h t h14 h12 _x2 h0 h2 h3 h6 h7 h8 h9 h10
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c4881 h t h16 h1 _x2
  have h18 : ¬ p false 5 6 := fun t => c344 h h16 _x2 h3 t h12 h9
  have h19 : ¬ p false 1 4 := fun t => c224 h h16 _x2 h3 h5 t h9
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h21 : ¬ p true 3 6 := fun t => c775 h h7 h10 h0 h20 t h8
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : ¬ p false 0 5 := fun t => c342 h t _x2 h3 h22 h9 h12
  have h24 : ¬ p false 2 4 := fun t => c164 h _x2 h1 h9 h22 h5 t
  exact c1783 h h17 h19 h24 h11 h23 _x14 h13 h18
theorem c15415 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 2 3 := fun t => c156 h _x4 h0 h6 t h2 h4
  have h8 : ¬ p false 0 5 := fun t => c4303 h h6 h5 h1 h4 h2 _x17 _x42 t _x4 _x3
  have h9 : ¬ p false 5 6 := fun t => c508 h _x4 h0 h6 _x17 t h4
  have h10 : ¬ p false 2 4 := fun t => c162 h _x4 h0 h6 _x18 h2 t
  exact c1534 h _x2 _x7 h7 h10 h8 _x10 _x19 h9
theorem c15416 (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 2 := fun t => c15414 h t _x14 _x19 _x29 _x7
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 0 3 := fun t => c101 h t h4 h2 h6 h1 h5
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h11 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 3 6 := fun t => c775 h h1 h13 h2 _x42 t h5
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c15415 h t h15 _x42 h0 h8 _x10 h3 _x19 _x29 _x7
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c465 h h17 h4 t _x42 h6 h1
  have h19 : ¬ p true 1 6 := fun t => c457 h h17 h4 h2 _x42 t h1
  have h20 : ¬ p true 4 6 := fun t => c437 h h17 h4 h13 h6 _x42 t
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c1756 h h7 _x29 t _x38 h11 h19 h18 h20)
  have h23 : ¬ p true 0 5 := fun t => c87 h t h4 h22 h5 h1 h6
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h25 : ¬ p false 3 4 := fun t => c542 h h24 h9 h21 h12 t h0
  have h26 : ¬ p false 2 3 := fun t => c298 h h24 h9 h21 h10 t h0
  have h27 : ¬ p false 1 4 := fun t => c522 h h24 h9 t h12 h15 h0
  exact c1486 h h3 _x7 h26 _x14 h16 h27 h25 _x19
theorem c15417 (_x12 : p false 2 3) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 0 4 := fun t => c508 h t _x1 h0 h1 h2 _x20
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 2 4 := fun t => c154 h h5 _x1 h0 _x12 t _x20
  have h7 : ¬ p false 0 5 := fun t => c276 h t _x1 h0 _x12 _x15 h2
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : ¬ p true 2 3 := fun t => c87 h h9 _x23 t _x37 _x30 _x31
  have h11 : ¬ p true 2 6 := fun t => c15314 h h9 _x38 _x31 h4 h8 _x24 t _x27 _x30 _x37 _x29 _x28
  have h12 : ¬ p true 4 6 := fun t => c12199 h _x23 _x40 _x42 _x37 h9 h10 h11 h4 _x31 t _x28 _x29 _x27
  exact c1753 h _x24 _x29 h10 _x38 _x27 h11 h12 _x42
theorem c15418 (_x38 : ¬ p true 3 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 0 2 := fun t => c15414 h t _x14 _x19 _x29 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 0 3 := fun t => c101 h t h3 h1 h5 h0 h4
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h11 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h11)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h16 : ¬ p true 5 6 := fun t => c15416 h t _x38 _x10 _x14 _x19 _x29 _x7
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c524 h h7 h8 t h12 h17 h15
  have h19 : ¬ p false 0 4 := fun t => c508 h t h8 h13 h15 h17 h12
  have h20 : ¬ p false 2 3 := fun t => c15417 h t h16 _x38 h6 h5 h3 h8 h9 h10 h12 h11 h0 h4 _x29 h14
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c1486 h h2 _x7 h20 _x14 h19 h18 t _x19)
  have h23 : ¬ p true 0 5 := fun t => c87 h t h3 h21 h4 h0 h5
  have h24 : ¬ p false 0 5 := fun t => c504 h t h8 h13 h22 h12 h17
  exact c5 h h24 h23
theorem c15419 (_x42 : p true 5 6) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 _x35 _x42 t _x37
  have h1 : ¬ p true 2 6 := fun t => c787 h _x30 _x28 t _x42 _x38 _x37
  have h2 : ¬ p true 4 6 := fun t => c745 h _x31 _x28 _x33 _x37 t _x42
  have h3 : ¬ p true 1 6 := fun t => c835 h t _x30 _x37 _x33 _x35 _x42
  exact c1146 h _x22 _x24 _x25 _x26 h3 h1 h0 h2
theorem c15420 (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c781 h _x30 _x28 t _x39 _x38 _x40
  have h1 : ¬ p true 1 6 := fun t => c771 h t _x28 _x35 _x40 _x37 _x39
  have h2 : ¬ p true 4 6 := fun t => c769 h _x30 _x28 _x35 _x38 _x39 t
  exact c1144 h _x22 _x24 _x25 _x26 h1 h0 h2 _x42
theorem c15421 (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15414 h t _x14 _x19 _x29 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h6 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h13 : ¬ p true 0 3 := fun t => c101 h t h1 h2 h12 h8 h9
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c15418 h t _x10 _x14 _x19 _x29 _x7)
  have h15 : ¬ p true 0 1 := fun t => c53 h h1 t h8 h9 h14 h2
  have h16 : ¬ p true 0 5 := fun t => c75 h t h1 h11 h8 h9 h14
  have h17 : ¬ p true 0 4 := fun t => c79 h t h1 h11 h12 h14 h9
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c156 h h18 h3 h10 t h5 h7
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 5 6 := fun t => c15419 h t h20 h17 h16 h15 h14 h13 h12 h2 h8 h9 h11
  have h22 : ¬ p true 3 6 := fun t => c15420 h t h21 h17 h16 h15 h14 h13 h2 h4 h8 h9 h11
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c12515 h h22 h14 h16 h8 h21 h18 t h1 h9 h12 h3 h11 h10)
  have h24 : ¬ p true 4 6 := fun t => c783 h h12 h11 h23 t h9 h14
  exact c15328 h h2 h24 h17 h14 h22 h1 h4 h23 h8 h9 h11
theorem c15422 (_x5 : p false 0 5) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15421 h t _x14 _x19 _x29 _x7)
  have h1 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h5 : ¬ p false 3 4 := fun t => c526 h h2 h4 h0 _x17 t h3
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h11 : ¬ p false 0 2 := fun t => c15414 h t _x14 _x19 _x29 _x7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 2 3 := fun t => c12612 h h6 h9 h10 t h12 h0 h4 h8 h7 h2
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : ¬ p false 1 4 := fun t => c614 h h2 _x5 _x17 h7 t h3
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c1486 h h11 _x7 h13 _x14 t h15 h5 _x19)
  have h17 : ¬ p false 3 6 := fun t => c15386 h _x5 t h15 h11 _x14 h0 _x19 _x29 _x7
  have h18 : ¬ p false 5 6 := fun t => c508 h h16 h4 h7 _x17 t h3
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  exact c775 h h10 h8 h14 h20 h19 h9
theorem c15423 (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15421 h t _x14 _x19 _x29 _x7)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h5 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 0 5 := fun t => c15422 h t _x17 _x14 _x19 _x29 _x7
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c123 h h13 t h9 h8 h11 h1
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c11989 h h4 h0 h6 t h2 _x14 _x7 h15 h3 _x17 h7)
  have h17 : ¬ p false 5 6 := fun t => c556 h h16 h15 h10 h0 t h6
  have h18 : ¬ p false 3 6 := fun t => c528 h h16 h2 h0 _x17 t h6
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  exact c775 h h8 h11 h1 h19 h20 h9
theorem c15424 (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 0 2 := fun t => c15414 h t _x14 _x19 _x29 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : ¬ p false 3 5 := fun t => c15423 h t _x14 _x19 _x29 _x7
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c75 h t h3 h1 h4 h0 h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 0 3 := fun t => c77 h t h3 h1 h4 h9 h6
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c15421 h t _x14 _x19 _x29 _x7)
  have h13 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h13)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c15386 h h8 _x18 t h2 _x14 h12 _x19 _x29 _x7)
  exact c582 h h8 h11 _x18 h14 h15 h12
theorem c15425 (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 0 2 := fun t => c15414 h t _x14 _x19 _x29 _x7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c15421 h t _x14 _x19 _x29 _x7)
  have h14 : ¬ p false 2 3 := fun t => c12612 h h2 h7 h6 t h12 h13 h0 h9 h8 h5
  have h15 : ¬ p false 3 5 := fun t => c15423 h t _x14 _x19 _x29 _x7
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c77 h t h12 h9 h6 h1 h16
  have h18 : ¬ p true 0 5 := fun t => c75 h t h12 h9 h6 h7 h16
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : ¬ p false 3 4 := fun t => c610 h h5 h20 h13 h8 t h4
  have h22 : ¬ p false 3 6 := fun t => c15424 h t _x14 _x19 _x29 _x7
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p true 5 6 := fun t => c775 h h6 h9 h10 t h23 h7
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h26 : ¬ p false 0 4 := fun t => c556 h t h19 h8 h13 h25 h4
  have h27 : ¬ p false 1 4 := fun t => c552 h h20 h19 h8 t h4 h25
  exact c1486 h h11 _x7 h14 _x14 h26 h27 h21 _x19
theorem c15426 (_x39 : p true 3 6) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 4 := fun t => c757 h _x31 _x28 t _x37 _x39 _x42
  have h1 : ¬ p true 2 3 := fun t => c753 h _x30 _x28 t _x39 _x42 _x40
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  exact c154 h _x6 _x1 _x8 h3 h2 _x20
theorem c15427 (_x2 : p false 0 2) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 5 := fun t => c282 h t _x1 _x8 _x18 _x15 _x14
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 3 4 := fun t => c160 h _x2 _x1 _x8 t _x20 _x15
  have h4 : ¬ p false 5 6 := fun t => c284 h _x2 _x1 _x8 _x18 t _x14
  have h5 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 _x8 _x18 _x20 t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c125 h h1 t _x37 h6 _x28 h2
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c4881 h t h8 _x1 _x2
  have h10 : ¬ p false 1 4 := fun t => c224 h h8 _x2 _x15 _x20 t _x8
  exact c1784 h h9 h10 h5 h3 h0 _x10 _x17 h4
theorem c15428 (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 0 5 := fun t => c282 h t _x1 _x8 _x18 _x15 _x14
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 0 2 := fun t => c75 h h2 t _x28 _x30 _x37 h0
  have h4 : ¬ p false 0 2 := fun t => c15427 h t _x18 _x10 _x17 _x14 _x1 _x15 _x20 _x37 _x8 _x28
  exact c2 h h4 h3
theorem c15429 (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c15425 h t _x19 _x29 _x7)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h12 : ¬ p false 3 5 := fun t => c278 h h11 h9 h3 t h10 h8
  have h13 : ¬ p false 3 6 := fun t => c15428 h t _x10 h12 h10 h9 h8 h7 h5 h4 h3 h2
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c15426 h h14 t h0 h9 h1 h7 h11 h5 h4 h3 h2
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c274 h h11 h9 h3 t h10 h16
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 4 6 := fun t => c751 h h0 h2 h18 h14 t h1
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h21 : ¬ p true 2 6 := fun t => c781 h h5 h2 t h14 h20 h1
  have h22 : ¬ p false 3 4 := fun t => c160 h _x2 h9 h3 t h7 h8
  have h23 : ¬ p false 1 4 := fun t => c404 h _x2 h9 t h7 h16 h10
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c1212 h _x7 h23 _x10 t h17 h22 h12 h13)
  have h25 : ¬ p false 0 3 := fun t => c336 h t _x2 h10 h16 h24 h3
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c3 h h25 t)
  have h27 : ¬ p true 0 2 := fun t => c77 h h26 t h2 h5 h1 h20
  have h28 : ¬ p true 0 5 := fun t => c115 h t h26 h18 h2 h5 h1
  have h29 : ¬ p true 0 4 := fun t => c117 h t h26 h18 h2 h0 h1
  have h30 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h28)
  have h31 : ¬ p false 2 4 := fun t => c422 h h30 h9 h24 h7 t h10
  have h32 : p true 2 4 := Classical.byContradiction (fun t => c13 h h31 t)
  have h33 : ¬ p true 1 6 := fun t => c759 h t h2 h32 h1 h20 h14
  have h34 : ¬ p true 0 1 := fun t => c29 h h26 t h2 h32 h1 h20
  exact c1149 h h34 h27 h29 h28 h33 h21 h19 h15
theorem c15430 (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h1 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c15425 h t _x19 _x29 _x7)
  have h6 : ¬ p false 3 5 := fun t => c278 h h2 h3 h4 t h5 h0
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : ¬ p false 3 6 := fun t => c15428 h t _x10 h6 h5 h3 h0 h9 h10 h11 h4 h12
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c15426 h h15 t h13 h3 h8 h9 h2 h10 h11 h4 h12
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c274 h h2 h3 h4 t h5 h17
  have h19 : ¬ p false 0 2 := fun t => c15429 h t _x10 _x19 _x29 _x7
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 0 3 := fun t => c77 h t h20 h12 h10 h8 h7
  have h22 : ¬ p true 0 5 := fun t => c75 h t h20 h12 h10 h11 h7
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h25 : ¬ p false 1 4 := fun t => c402 h h24 h3 t h9 h0 h5
  have h26 : ¬ p false 3 4 := fun t => c688 h h24 h23 t h9 h0 h5
  have h27 : ¬ p false 1 6 := fun t => c352 h h24 h23 h4 t h0 h5
  exact c1212 h _x7 h25 _x10 h27 h18 h26 h6 h14
theorem c15431 (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h1 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15398 h t _x19 _x29 _x7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c15425 h t _x19 _x29 _x7)
  have h10 : ¬ p false 3 5 := fun t => c278 h h3 h8 h5 t h9 h0
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c15430 h t _x19 _x29 _x7)
  have h13 : ¬ p false 0 4 := fun t => c408 h t h8 h12 h9 h0 h2
  have h14 : ¬ p false 2 4 := fun t => c406 h h3 h8 h12 h9 t h2
  have h15 : ¬ p false 0 3 := fun t => c350 h h3 t h5 h12 h9 h0
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h19 : ¬ p true 2 5 := fun t => c129 h h16 h18 h11 t h6 h4
  have h20 : ¬ p true 0 1 := fun t => c29 h h18 t h6 h17 h7 h11
  have h21 : ¬ p true 1 5 := fun t => c127 h h16 h18 h11 t h6 h17
  have h22 : ¬ p true 0 2 := fun t => c77 h h18 t h6 h4 h7 h11
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h22)
  have h24 : ¬ p false 1 4 := fun t => c450 h h3 h23 h9 h12 t h2
  have h25 : ¬ p false 3 6 := fun t => c330 h h3 h23 h9 h12 h5 t
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h27 : p false 2 3 := Classical.byContradiction (fun t => c1621 h h15 t h10 h25 h13 h24 h14 _x19)
  have h28 : ¬ p true 2 6 := fun t => c781 h h4 h6 t h26 h11 h7
  have h29 : ¬ p true 1 6 := fun t => c247 h h16 h18 h26 t h6 h17
  have h30 : ¬ p false 5 6 := fun t => c322 h h3 h23 h27 h5 h12 t
  have h31 : p true 2 3 := Classical.byContradiction (fun t => c1199 h h20 _x29 h21 h29 h22 t h19 h28)
  have h32 : p true 5 6 := Classical.byContradiction (fun t => c21 h h30 t)
  exact c753 h h4 h6 h31 h26 h32 h7
theorem c15432 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x18 : p false 3 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p false 0 3 := fun t => c664 h t _x2 _x15 _x20 _x19 _x17
  have h1 : ¬ p false 0 4 := fun t => c660 h t _x2 _x15 _x18 _x17 _x19
  have h2 : ¬ p false 2 3 := fun t => c626 h _x6 _x2 t _x17 _x19 _x20
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  exact c121 h h4 h3 h5 _x35 _x31 _x30
theorem c15433 (_x24 : p true 0 3) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x35 : p true 2 5) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h6)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p false 3 5 := fun t => c15432 h t _x2 _x18 _x35 h10 h9 h0 h8 h7 h5
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c31 h t h2 h3 _x35 h12 h4
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c222 h h14 _x2 h0 _x18 h1 t
  have h16 : ¬ p true 0 5 := fun t => c123 h t _x24 h4 h5 h3 _x35
  have h17 : ¬ p true 2 4 := fun t => c61 h _x24 h2 h10 _x35 t h4
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h20 : ¬ p false 3 4 := fun t => c658 h h18 _x2 h0 _x18 t h9
  have h21 : ¬ p false 2 3 := fun t => c630 h h18 _x2 t _x18 h8 h9
  have h22 : ¬ p false 0 3 := fun t => c698 h h18 t _x18 h0 h19 h9
  exact c1236 h _x1 _x7 h15 _x10 h22 h21 h20 h11
theorem c15434 (_x12 : p false 2 3) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c630 h t _x2 _x12 _x18 _x20 _x19
  have h1 : ¬ p false 5 6 := fun t => c680 h _x4 _x3 _x12 _x15 t _x19
  exact c13178 h _x18 _x17 _x20 _x8 _x2 h0 _x12 _x14 _x4 _x15 h1
theorem c15435 (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x42 : p true 5 6) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 3 6 := fun t => c775 h h1 h2 h4 _x42 t h3
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h10 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h10)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p false 3 5 := fun t => c15432 h t _x2 h6 h4 h7 h8 h9 h11 h12 h1
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c787 h h1 h2 t _x42 h15 h3
  have h17 : ¬ p true 0 2 := fun t => c53 h t h0 h1 h3 h15 h4
  have h18 : ¬ p true 0 4 := fun t => c31 h t h0 h2 h4 h15 h3
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p true 0 3 := fun t => c15433 h t _x2 _x1 h6 h4 _x10 _x29 _x7
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c15434 h t h21 h19 h14 _x2 h6 _x14 h8 h9 h11 h13
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p true 4 6 := fun t => c12084 h h4 h22 h19 h14 _x10 _x1 t _x7 h13 h10
  have h25 : ¬ p true 1 6 := fun t => c835 h t h1 h3 h23 h4 _x42
  have h26 : ¬ p true 0 5 := fun t => c51 h t h0 h1 h3 h23 h4
  exact c1141 h h17 h20 h18 h26 h25 h16 h5 h24
theorem c15436 (_x12 : p false 2 3) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p false 2 4 := fun t => c694 h h1 h2 h0 _x19 t _x15
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p false 0 5 := fun t => c678 h t h2 _x12 _x15 _x20 _x19
  have h6 : ¬ p false 0 4 := fun t => c724 h h1 t _x19 h0 _x12 _x15
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h9 : ¬ p true 2 6 := fun t => c15314 h h7 _x38 _x31 h8 h4 _x24 t _x27 _x30 _x37 _x29 _x28
  exact c15350 h h8 h4 _x42 h9 _x38 _x24 _x35 _x31 _x22 _x27 _x37 _x29 _x28
theorem c15437 (_x1 : ¬ p false 0 1) (_x42 : p true 5 6) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 0 2 := fun t => c15435 h t _x1 _x42 _x14 _x10 _x29 _x7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c101 h t h12 h0 h1 h6 h7
  have h14 : ¬ p true 3 5 := fun t => c53 h h12 h10 h6 h7 t h0
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 2 3 := fun t => c15436 h t h14 h13 h10 _x42 h0 h1 h2 h3 h5 h4 h6 h7 _x29 h9
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c835 h t h6 h7 h17 h0 _x42
  have h19 : ¬ p true 0 5 := fun t => c51 h t h10 h6 h7 h17 h0
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  exact c558 h h21 h15 h8 h20 h5 h2
theorem c15438 (_x42 : p true 5 6) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 3 6 := fun t => c775 h h6 h9 h0 _x42 t h7
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c15437 h t _x42 _x14 _x10 _x29 _x7)
  have h13 : ¬ p false 3 5 := fun t => c506 h h5 h12 h8 t h1 h4
  have h14 : ¬ p false 0 5 := fun t => c510 h t h12 h8 h11 h4 h1
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : ¬ p true 0 2 := fun t => c75 h h16 t h9 h6 h7 h15
  have h18 : ¬ p true 0 3 := fun t => c123 h h16 t h7 h6 h9 h0
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  exact c15406 h _x42 h18 h15 _x10 h19 _x14 h12 h2 h4 h6 h7 h8 h9
theorem c15439 (_x17 : p false 3 5) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 3 := fun t => c664 h t _x2 h1 h3 h0 _x17
  have h7 : ¬ p false 2 3 := fun t => c626 h h4 _x2 t _x17 h0 h3
  have h8 : ¬ p false 3 4 := fun t => c662 h _x5 _x2 h1 h3 t _x17
  have h9 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 h1 t h5 _x17
  have h10 : ¬ p false 1 4 := fun t => c614 h h4 _x5 _x17 h5 t h3
  exact c1215 h _x7 h10 _x10 h9 h6 h7 h8 _x18
theorem c15440 (_x12 : p false 2 3) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c15439 h t _x5 _x18 _x2 _x10 _x29 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 3 := fun t => c678 h _x5 t _x12 h2 h4 h1
  have h8 : ¬ p false 1 4 := fun t => c202 h h5 _x2 _x12 h6 t h4
  have h9 : ¬ p false 1 6 := fun t => c324 h _x5 _x2 _x12 h6 t _x21
  have h10 : ¬ p false 3 4 := fun t => c624 h _x5 _x2 _x12 t h4 _x21
  exact c1213 h _x7 h8 _x10 h9 h7 h10 h0 _x18
theorem c15441 (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 h1 h3 t h4
  have h6 : ¬ p false 3 4 := fun t => c668 h _x3 _x2 h1 _x21 h0 t
  exact c1232 h _x1 _x7 h5 _x10 _x12 h6 _x17 _x18
theorem c15442 (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15438 h t _x14 _x10 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 0 5 := fun t => c123 h t _x24 h6 h5 h7 h2
  have h9 : ¬ p false 3 6 := fun t => c15433 h _x24 _x2 _x1 t h2 _x10 _x29 _x7
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : ¬ p false 3 5 := fun t => c15439 h t h10 h9 _x2 _x10 _x29 _x7
  have h12 : ¬ p false 2 3 := fun t => c15440 h t h10 h9 _x2 h1 _x10 _x29 _x7
  have h13 : ¬ p false 0 3 := fun t => c15441 h t h12 h11 h9 _x1 _x2 h1 _x10 _x29 _x7
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1224 h _x1 _x7 _x10 t h13 h12 h11 h9)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c1234 h _x1 _x7 t _x10 h13 h12 h11 h9)
  exact c458 h h10 _x2 h4 h14 h15 h3
theorem c15443 (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15438 h t _x14 _x10 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h5 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 0 3 := fun t => c15442 h t _x1 _x2 _x14 _x10 _x29 _x7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c664 h h13 _x2 h4 h6 h3 t
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c53 h t h11 h7 h8 h15 h2
  have h17 : ¬ p true 0 4 := fun t => c31 h t h11 h10 h2 h15 h8
  have h18 : ¬ p true 2 6 := fun t => c15341 h h2 h11 h15 h3 h13 t h7 h8 h9 h10
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : ¬ p false 2 3 := fun t => c680 h h19 h13 t h4 h1 h3
  have h21 : ¬ p false 1 6 := fun t => c560 h h19 h13 h9 t h1 h3
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : ¬ p true 4 6 := fun t => c12084 h h2 h20 h19 h14 _x10 _x1 t _x7 h9 h5
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c15441 h h13 h20 h14 t _x1 _x2 h1 _x10 _x29 _x7)
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h26 : ¬ p true 0 5 := fun t => c51 h t h11 h7 h8 h22 h2
  have h27 : ¬ p false 2 4 := fun t => c640 h h13 _x2 t h3 h1 h24
  have h28 : p true 3 6 := Classical.byContradiction (fun t => c1137 h h16 h12 h17 h26 h18 t h23 h0)
  have h29 : p true 2 4 := Classical.byContradiction (fun t => c13 h h27 t)
  exact c831 h h25 h7 h29 h2 h15 h28
theorem c15444 (_x24 : p true 0 3) (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15443 h t _x2 _x14 _x10 _x29 _x7)
  have h6 : ¬ p false 3 5 := fun t => c506 h h1 h5 h4 t h2 h3
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c15438 h t _x14 _x10 _x29 _x7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c502 h h1 h5 h4 t h2 h9
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h12 : ¬ p false 1 4 := fun t => c400 h _x2 h5 t h2 h9 h11
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : ¬ p true 2 6 := fun t => c15290 h _x10 _x2 h2 _x24 t _x29 _x7
  have h19 : ¬ p true 0 2 := fun t => c101 h _x24 t h13 h14 h15 h16
  have h20 : ¬ p true 0 5 := fun t => c123 h t _x24 h16 h15 h17 h13
  have h21 : ¬ p false 3 6 := fun t => c15291 h t _x2 h9 h5 h2 _x24 h3 h15 h16 h4 h17
  have h22 : ¬ p true 0 4 := fun t => c129 h t _x24 h7 h13 h17 h15
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h25 : ¬ p false 2 3 := fun t => c276 h h23 h5 h4 t h11 h9
  have h26 : ¬ p true 4 6 := fun t => c769 h h15 h17 h13 h7 h24 t
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c1212 h _x7 h12 _x10 t h25 h10 h6 h21)
  have h28 : ¬ p false 2 4 := fun t => c7895 h h27 h11 h5 h2 h16 h9 h17 t h15 h7
  have h29 : p true 2 4 := Classical.byContradiction (fun t => c13 h h28 t)
  have h30 : ¬ p true 0 1 := fun t => c49 h _x24 t h15 h29 h13 h7
  have h31 : ¬ p true 1 6 := fun t => c831 h t h15 h29 h13 h7 h24
  exact c1149 h h30 h19 h22 h20 h31 h18 h26 h8
theorem c15445 (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15438 h t _x14 _x10 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15443 h t _x2 _x14 _x10 _x29 _x7)
  have h9 : ¬ p false 3 5 := fun t => c506 h h6 h8 h7 t h2 h5
  have h10 : ¬ p false 1 4 := fun t => c400 h _x2 h8 t h2 h1 h3
  have h11 : ¬ p false 3 4 := fun t => c502 h h6 h8 h7 t h2 h1
  have h12 : ¬ p true 0 3 := fun t => c15444 h t _x2 _x14 _x10 _x29 _x7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c4881 h t h13 h8 _x2
  have h15 : ¬ p false 2 3 := fun t => c15407 h t h9 h1 h10 h14 _x10 h11 _x14 h8 h3 h5 h6 h7
  have h16 : ¬ p false 2 4 := fun t => c15408 h t h15 h9 h13 _x10 _x2 h8 _x29 _x7
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c1786 h h14 h10 h16 h11 t _x10 _x14 h9)
  have h18 : ¬ p false 3 6 := fun t => c510 h h17 h8 h7 t h5 h2
  have h19 : ¬ p false 1 6 := fun t => c558 h h17 h13 h7 t h5 h2
  exact c1212 h _x7 h10 _x10 h19 h15 h11 h9 h18
theorem c15446 (_x12 : p false 2 3) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c101 h t _x23 _x35 _x31 _x30 _x37
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 3 5 := fun t => c53 h _x23 _x22 _x30 _x37 t _x35
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c694 h h2 h1 h4 _x19 t _x15
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c678 h t h1 _x12 _x15 _x20 _x19
  have h8 : ¬ p false 0 4 := fun t => c724 h h2 t _x19 h4 _x12 _x15
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h11 : ¬ p true 2 3 := fun t => c87 h h9 _x23 t _x37 _x30 _x31
  have h12 : ¬ p true 2 6 := fun t => c15314 h h9 h3 _x31 h10 h6 h0 t _x27 _x30 _x37 _x29 _x28
  have h13 : ¬ p true 4 6 := fun t => c12169 h h9 _x30 _x19 h11 h12 h10 _x35 h4 _x22 t _x28 _x29 _x27
  exact c1753 h h0 _x29 h11 h3 _x27 h12 h13 _x42
theorem c15447 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x42 : ¬ p true 5 6) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 0 3 := fun t => c101 h t h5 h3 h4 _x30 _x37
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c550 h h2 h7 h1 t _x19 h0
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 3 5 := fun t => c53 h h5 h9 _x30 _x37 t h3
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c694 h h2 h7 h11 _x19 t _x15
  have h13 : ¬ p false 2 3 := fun t => c15446 h t h9 h5 _x42 h3 h4 _x19 _x15 _x20 _x27 _x30 _x37 _x29 _x28
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p false 0 4 := fun t => c7454 h _x1 h7 _x14 _x10 h13 _x2 t _x19 h0 h12 h8
  have h16 : ¬ p true 0 4 := fun t => c59 h t h9 h4 h3 h14 _x37
  exact c4 h h15 h16
theorem c15448 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 5 6 := fun t => c15438 h t _x14 _x10 _x29 _x7
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c15445 h t _x14 _x10 _x29 _x7
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c101 h t h14 h10 h0 h6 h7
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c550 h h5 h16 h8 t h1 h12
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c15447 h t h13 h11 _x14 _x10 h1 h2 h4 h3 h6 h7 _x29 h9)
  have h19 : ¬ p false 3 5 := fun t => c506 h h5 h18 h8 t h1 h4
  have h20 : ¬ p false 3 4 := fun t => c502 h h5 h18 h8 t h1 h12
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h22 : ¬ p true 0 5 := fun t => c75 h t h14 h9 h6 h7 h21
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h24 : ¬ p false 3 6 := fun t => c510 h h23 h18 h8 t h4 h1
  have h25 : ¬ p false 2 3 := fun t => c276 h h23 h18 h8 t h2 h12
  have h26 : ¬ p false 1 6 := fun t => c558 h h23 h16 h8 t h4 h1
  exact c1212 h _x7 h17 _x10 h26 h25 h20 h19 h24
theorem c15449 (_x12 : p false 2 3) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 0 3 := fun t => c674 h h4 t _x12 h0 h1 h3
  have h9 : ¬ p false 1 4 := fun t => c202 h h4 _x2 _x12 h7 t h3
  have h10 : ¬ p false 3 5 := fun t => c626 h h4 _x2 _x12 t h1 h3
  have h11 : ¬ p false 1 6 := fun t => c794 h t h7 _x12 h0 h1 h3
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : ¬ p true 0 4 := fun t => c577 h t _x24 h12 _x42 h13 h5
  have h15 : ¬ p true 0 5 := fun t => c565 h t _x24 h6 h5 h13 _x42
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h18 : ¬ p false 3 6 := fun t => c722 h h4 h16 h1 h0 _x12 t
  have h19 : ¬ p false 3 4 := fun t => c730 h h4 h17 h0 _x12 t h3
  exact c1233 h _x1 _x7 h9 _x10 h8 h19 h10 h18
theorem c15450 (_x17 : p false 3 5) (_x12 : ¬ p false 2 3) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 4 6 := fun t => c537 h _x24 h1 h2 _x42 t _x37
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 0 3 := fun t => c664 h t _x2 _x15 _x20 _x19 _x17
  have h6 : ¬ p false 1 6 := fun t => c334 h h4 _x2 _x14 _x17 _x8 t
  have h7 : ¬ p false 1 4 := fun t => c812 h t _x8 _x17 _x14 _x15 _x20
  have h8 : ¬ p false 3 4 := fun t => c646 h h4 _x2 _x14 _x17 t _x20
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c1220 h _x1 h7 _x10 h6 h5 _x12 h8 t)
  have h11 : ¬ p true 4 5 := fun t => c549 h _x24 h1 h9 _x42 t _x37
  have h12 : ¬ p true 0 5 := fun t => c565 h t _x24 _x37 _x30 h9 _x42
  have h13 : ¬ p true 2 5 := fun t => c835 h h9 _x30 _x37 h0 t _x42
  have h14 : ¬ p false 0 4 := fun t => c660 h t _x2 _x15 h10 _x17 _x19
  have h15 : ¬ p false 2 4 := fun t => c638 h h4 _x2 t _x19 _x17 h10
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : ¬ p true 3 5 := fun t => c577 h h16 _x24 t _x42 h9 _x30
  have h19 : ¬ p true 3 6 := fun t => c585 h h16 _x24 t _x42 h2 _x30
  exact c11438 h h13 h19 h3 _x37 h1 h18 _x24 h11 h17 _x27 h12
theorem c15452 (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 3 4 := fun t => c686 h h5 _x3 t h1 h0 h2
  have h8 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 h2 h4 t h6
  have h9 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 h0 h1 h4 t
  exact c1232 h _x1 _x7 h8 _x10 _x12 h7 _x17 h9
end A5.SevenCert
