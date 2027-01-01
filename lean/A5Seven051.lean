import A5Seven050
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c11149 (_x9 : p false 1 4) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c394 h _x6 _x1 _x9 _x13 t _x21
  exact c10493 h _x21 _x1 _x9 _x16 _x7 _x12 h0 _x13 _x6 _x29
theorem c11150 (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c11146 h t _x12 _x13 _x27 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c11129 h t _x12 _x13 _x27 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p false 4 5 := fun t => c11147 h t _x12 _x13 _x27 _x29
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c819 h t _x29 h6 h7 h8 h10
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c490 h h0 h2 h12 h4 _x13 t
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c11144 h t _x12 _x13 _x27 _x29)
  have h17 : ¬ p false 3 4 := fun t => c26 h h2 h16 h4 _x13 t h15
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h20 : ¬ p false 0 4 := fun t => c474 h h0 t _x13 h4 h12 _x21
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c157 h h21 t _x29 h19 h7 h14
  have h23 : ¬ p true 1 6 := fun t => c11148 h t h22 h21 h11 h10 h18 h7 h19 h8 _x29
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p false 1 4 := fun t => c11149 h t _x21 h17 h16 _x12 h4 _x13 h0 _x29
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c10518 h _x21 h16 h25 h17 h4 _x12 t _x13 h0 _x29)
  have h27 : ¬ p true 0 3 := fun t => c10806 h t h12 h25 h4 h7 h14 h16 _x12 h15 h26 _x13 h0 _x29
  have h28 : ¬ p false 0 3 := fun t => c364 h h0 t h15 h26 h4 h24
  exact c3 h h28 h27
theorem c11151 (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c11129 h t _x12 _x13 _x27 _x29)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c11144 h t _x12 _x13 _x27 _x29)
  have h10 : ¬ p false 3 4 := fun t => c26 h h5 h9 h1 _x13 t h7
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p false 3 6 := fun t => c11146 h t _x12 _x13 _x27 _x29
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p false 4 5 := fun t => c11147 h t _x12 _x13 _x27 _x29
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c819 h t _x29 h13 h8 h2 h15
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c490 h h3 h5 h17 h1 _x13 t
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p false 5 6 := fun t => c11150 h t _x12 _x13 _x27 _x29
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 2 5 := fun t => c3012 h h13 h11 h6 t h21 h2 h8 h19 h15
  have h23 : ¬ p true 1 6 := fun t => c791 h t _x29 h6 h2 h15 h21
  have h24 : ¬ p true 1 4 := fun t => c801 h t _x29 h6 h8 h21 h15
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  exact c496 h h3 h5 h25 _x13 h27 h26
theorem c11152 (_x19 : p false 4 5) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c738 h _x6 h1 _x19 _x13 _x12 t
  have h3 : ¬ p false 1 4 := fun t => c498 h _x6 h1 _x19 t _x7 _x15
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  exact c8000 h _x1 h0 h4 _x29 h3 _x17
theorem c11153 (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p false 0 4 := fun t => c708 h _x5 t _x13 _x12 h0 _x21
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 3 4 := fun t => c636 h _x5 h3 _x13 t h0 _x21
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 1 5 := fun t => c370 h h7 _x5 t h6 _x12 h0
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p false 1 3 := fun t => c312 h _x5 h3 h6 t h0 _x21
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 5 6 := fun t => c547 h h2 h12 _x32 t _x38 h5
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c1603 h _x23 _x28 _x33 _x35 _x27 _x39 t h13)
  have h15 : ¬ p false 1 6 := fun t => c7234 h _x39 _x5 h9 _x23 _x33 t _x35 h2 h13 _x28 _x30 _x38
  have h16 : ¬ p true 0 3 := fun t => c545 h t h12 _x32 h14 h11 _x38
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c1268 h _x1 h10 h8 h15 h1 h4 _x19 t)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  exact c672 h _x5 h18 _x12 _x13 h17 _x21
theorem c11154 (_x39 : ¬ p true 3 6) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x38 : p true 3 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h1 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 _x38 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : ¬ p false 1 5 := fun t => c370 h h7 h9 t h5 h0 h10
  have h12 : ¬ p false 1 3 := fun t => c312 h h9 h2 h5 t h10 _x21
  have h13 : ¬ p false 3 4 := fun t => c636 h h9 h2 _x13 t h10 _x21
  have h14 : ¬ p false 0 4 := fun t => c708 h h9 t _x13 h0 h10 _x21
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h16 : ¬ p false 1 4 := fun t => c11088 h t _x19 h13 h12 _x21 h2 _x15 _x1 h5 _x13 h7 h9
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : ¬ p true 2 3 := fun t => c63 h h17 h3 h15 _x38 t h6
  have h20 : ¬ p true 2 5 := fun t => c43 h h17 h3 _x29 _x38 t h6
  have h21 : ¬ p true 1 6 := fun t => c11153 h t h20 h19 h18 _x39 _x21 _x19 h1 _x38 _x1 h0 h4 _x13 _x27 h9
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c1606 h h1 h4 h19 h20 _x27 h21 _x39 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c1605 h h1 h4 h19 h20 _x27 h21 _x39 t)
  exact c509 h h17 h3 _x29 _x38 h23 h22
theorem c11155 (_x21 : p false 5 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h4 : ¬ p false 4 5 := fun t => c11152 h t _x15 _x17 _x1 h3 h2 _x13 h0 _x29
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 2 := fun t => c5792 h h3 _x29 h6 t
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c11154 h t _x21 h4 _x15 h6 _x1 _x13 _x27 _x29)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h10 h12 _x29 t _x17)
  have h14 : ¬ p false 1 6 := fun t => c444 h h11 h8 _x13 h13 t _x21
  have h15 : ¬ p false 0 4 := fun t => c468 h h11 t h13 h2 _x15 _x21
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  exact c541 h h17 h9 h16 h12 h6 h5
theorem c11156 (_x9 : p false 1 4) (_x18 : p false 3 6) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x38 : p true 3 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c370 h h2 h5 t h1 h3 _x18
  have h7 : ¬ p true 0 2 := fun t => c5792 h h3 _x29 _x38 t
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : ¬ p false 0 4 := fun t => c250 h h2 t _x9 h1 h3 _x18
  have h12 : ¬ p false 1 3 := fun t => c210 h h2 h8 _x13 _x9 t _x18
  have h13 : ¬ p false 3 4 := fun t => c194 h h2 h8 h1 _x9 t _x18
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c10564 h t h12 h11 h13 _x19 h6 _x1 _x42 _x9 h1 h3 h2)
  have h16 : ¬ p true 2 5 := fun t => c43 h h14 h9 _x29 _x38 t h10
  have h17 : ¬ p false 2 5 := fun t => c496 h h2 h5 t _x13 _x9 h15
  exact c14 h h17 h16
theorem c11157 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x38 : p true 3 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : ¬ p false 1 4 := fun t => c11156 h t _x18 h0 _x19 _x38 _x1 _x13 _x27 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h3 : ¬ p true 0 2 := fun t => c5792 h h2 _x29 _x38 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c732 h h8 h10 t _x13 _x16 _x18
  have h12 : ¬ p false 1 3 := fun t => c10575 h t h0 h4 _x38 _x16 _x15 h5 h7 h8 _x29
  have h13 : ¬ p false 1 6 := fun t => c11092 h _x16 t h4 _x18 h5 _x38 _x13 _x27 _x29
  exact c5730 h h11 _x21 h12 _x1 h1 h8 _x15 h13 _x13 _x19 _x16
theorem c11158 (_x32 : p true 1 6) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 2 3 := fun t => c791 h _x32 _x29 t h0 _x40 _x42
  have h3 : ¬ p true 2 5 := fun t => c803 h _x32 _x29 _x37 h0 t _x42
  have h4 : ¬ p true 0 4 := fun t => c547 h t _x22 _x32 _x42 _x38 _x37
  have h5 : ¬ p true 0 3 := fun t => c549 h t _x22 _x32 _x42 _x40 _x37
  exact c939 h h5 h4 h1 _x27 _x28 h2 h3 _x36
theorem c11159 (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 0 3 := fun t => c67 h t _x22 _x31 _x40 _x34 _x33
  have h2 : ¬ p true 0 4 := fun t => c63 h t _x22 _x31 _x38 _x33 _x34
  have h3 : ¬ p true 4 6 := fun t => c793 h _x31 _x29 _x33 _x34 t _x42
  exact c1141 h _x23 h1 h2 h0 _x32 _x36 _x39 h3
theorem c11160 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c61 h _x24 _x22 _x31 t _x34 _x37
  have h1 : ¬ p true 4 6 := fun t => c525 h _x24 _x22 _x30 t _x42 _x38
  exact c1606 h _x23 _x28 _x33 h0 _x27 _x32 _x39 h1
theorem c11161 (_x39 : ¬ p true 3 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h4 : ¬ p true 0 2 := fun t => c5792 h h3 _x29 _x38 t
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p false 1 5 := fun t => c370 h h9 h11 t h7 h3 h12
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p false 1 4 := fun t => c11156 h t h12 h0 _x19 _x38 _x1 _x13 _x27 _x29
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p false 3 4 := fun t => c11157 h t h12 _x21 _x19 h2 _x38 _x1 _x13 _x27 _x29
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c11158 h t h18 h0 h1 _x36 _x38 h5 h6 _x27 _x29
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p true 2 3 := fun t => c11159 h t h19 h14 _x39 h0 h1 _x36 h4 _x38 h5 h8 _x29
  have h22 : ¬ p true 0 3 := fun t => c11160 h t h21 h19 h18 h16 h14 _x39 h0 h4 _x38 h5 h6 h8 _x27
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : ¬ p false 0 4 := fun t => c246 h t h23 h12 h20 h7 _x13
  have h25 : ¬ p false 2 5 := fun t => c366 h h11 h23 h12 h20 h7 t
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h24 t)
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c14 h h25 t)
  exact c43 h h26 h5 _x29 _x38 h27 h8
theorem c11162 (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 h1 t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p false 4 5 := fun t => c11152 h t h10 _x17 _x1 h0 h6 _x13 h7 _x29
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p false 5 6 := fun t => c11155 h t h10 _x17 _x1 _x13 _x27 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c11161 h t h13 h11 _x36 h1 _x1 _x13 _x27 _x29)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h8 h15 _x29 t _x17)
  have h17 : ¬ p true 0 4 := fun t => c513 h t h4 _x29 h15 h14 h12
  have h18 : ¬ p true 4 6 := fun t => c10654 h h10 h6 h3 h14 t h16 h4 h15 h1 _x13 h7 h9
  have h19 : ¬ p false 1 5 := fun t => c492 h h7 h9 t h16 _x13 h10
  have h20 : ¬ p false 3 6 := fun t => c11156 h h16 t h14 h11 h1 _x1 _x13 _x27 _x29
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h23 : ¬ p false 1 3 := fun t => c252 h h7 h21 h16 t h0 h10
  have h24 : ¬ p false 0 3 := fun t => c234 h h7 t h0 h6 h16 h22
  have h25 : ¬ p false 2 5 := fun t => c494 h h7 h9 t h6 h16 h22
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c1672 h h24 h23 t h20 h19 h25 h11 h13)
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c14 h h25 t)
  exact c10563 h h26 h10 h4 h14 h16 h6 h0 h27 _x13 h7 _x29
theorem c11163 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c738 h _x6 h4 _x19 _x13 _x12 t
  have h6 : ¬ p false 1 4 := fun t => c430 h _x6 h2 _x7 t _x19 _x21
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  exact c8000 h _x1 h3 h7 _x29 h6 _x17
theorem c11164 (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11162 h t _x17 _x1 _x13 _x27 _x29)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h2 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c11163 h t _x21 _x17 _x1 h1 h7 _x13 h9 _x29
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c815 h t _x29 h2 h13 h8 h0
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c356 h h11 t h1 h7 h15 _x21
  have h17 : ¬ p false 1 4 := fun t => c444 h h11 h4 _x13 t h15 _x21
  have h18 : ¬ p false 0 4 := fun t => c476 h h11 t _x13 h7 h15 _x21
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h21 : ¬ p true 3 6 := fun t => c8000 h _x1 h10 t _x29 h17 _x17
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h23 : ¬ p true 2 5 := fun t => c49 h h19 h5 h20 h8 t h2
  have h24 : ¬ p true 5 6 := fun t => c817 h h20 _x29 h2 t h0 h8
  have h25 : ¬ p true 2 3 := fun t => c11100 h h22 h0 h5 h2 t _x13 _x27 _x29
  exact c1605 h h3 h6 h25 h23 _x27 h14 h21 h24
theorem c11165 (_x19 : p false 4 5) (_x21 : ¬ p false 5 6) (_x36 : p true 2 6) (_x17 : ¬ p false 3 5) (_x22 : p true 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p true 1 4 := fun t => c817 h t _x29 h1 h2 _x36 h0
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 h1 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c738 h h10 h12 _x19 _x13 h5 t
  have h14 : ¬ p false 1 6 := fun t => c500 h h10 h12 _x19 _x13 h9 t
  have h15 : ¬ p false 2 6 := fun t => c498 h h10 h12 _x19 h4 h9 t
  have h16 : ¬ p false 0 3 := fun t => c114 h h12 t h5 h9 h4 _x19
  have h17 : ¬ p false 1 3 := fun t => c82 h h12 h7 h5 t h4 _x19
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h21 : ¬ p true 0 4 := fun t => c163 h t _x22 _x29 h18 _x36 h0
  have h22 : ¬ p true 4 5 := fun t => c815 h h19 _x29 h1 t h0 _x36
  have h23 : ¬ p true 2 5 := fun t => c301 h h20 _x22 h19 _x36 t h1
  have h24 : ¬ p true 3 4 := fun t => c181 h h20 _x22 h19 _x36 h0 t
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c1511 h h6 h8 t h23 h21 h3 h24 h22)
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h27 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h24)
  have h28 : p false 4 6 := Classical.byContradiction (fun t => c10679 h h16 h25 h15 h17 _x21 t h14 h4 _x22 h7 h5 _x17 h12)
  exact c730 h h10 h12 h26 h5 h27 h28
theorem c11166 (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h2 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h5 t
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c11162 h t _x17 _x1 _x13 _x27 _x29)
  have h8 : ¬ p false 5 6 := fun t => c11164 h t _x17 _x1 _x13 _x27 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c817 h t _x29 h5 h9 h7 h3
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c11165 h t h8 h7 _x17 h0 _x13 _x27 _x29
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p false 3 6 := fun t => c11156 h h11 t h9 h12 h5 _x1 _x13 _x27 _x29
  have h15 : ¬ p true 1 6 := fun t => c815 h t _x29 h5 h13 h3 h7
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 0 4 := fun t => c163 h t h0 _x29 h16 h7 h3
  have h18 : ¬ p true 1 5 := fun t => c819 h t _x29 h16 h7 h3 h13
  exact c893 h h6 h17 h4 _x27 h2 h10 h18 h15
theorem c11167 (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x22 : p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1553 h _x23 _x28 _x33 _x36 h0 t _x40 _x42)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c6452 h _x28 h0 t _x25 _x42 _x40 _x39 _x33 _x22 _x23 _x29)
  exact c529 h _x25 _x22 h2 h1 _x39 _x41
theorem c11168 (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x22 : p true 0 1) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11167 h t _x42 _x33 _x23 _x36 _x39 _x25 _x41 _x22 _x28 _x29)
  have h2 : ¬ p true 1 5 := fun t => c533 h _x24 _x22 t h1 _x41 _x39
  have h3 : ¬ p true 3 5 := fun t => c545 h _x24 _x22 _x32 _x41 h1 t
  exact c1555 h _x23 _x28 _x33 _x36 h0 h2 h3 _x42
theorem c11169 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11166 h t _x1 _x13 _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 0 4 := fun t => c706 h h2 t _x13 h0 h1 _x21
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c380 h h2 h8 h1 h0 h6 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p false 4 6 := fun t => c734 h h2 h8 h1 h0 _x13 t
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h15 : ¬ p false 3 6 := fun t => c738 h h2 h8 _x19 _x13 h0 t
  have h16 : ¬ p false 0 3 := fun t => c670 h h2 t h0 _x13 _x19 _x21
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : ¬ p true 2 6 := fun t => c163 h h4 h13 _x29 h17 t h14
  have h20 : ¬ p true 0 2 := fun t => c165 h t h13 _x29 h17 h12 h14
  have h21 : ¬ p true 2 3 := fun t => c183 h h4 h13 h10 h17 t h14
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h23 : ¬ p false 3 4 := fun t => c736 h h2 h8 h1 t _x13 h22
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c11168 h t h21 h20 h19 h18 h17 h4 h10 h12 h13 h5 _x29)
  have h26 : ¬ p true 3 5 := fun t => c509 h h4 h13 _x29 t h25 h12
  have h27 : ¬ p true 4 5 := fun t => c513 h h4 h13 _x29 h17 h25 t
  have h28 : ¬ p true 1 5 := fun t => c535 h h4 h13 t h25 h17 h24
  exact c1556 h h20 h5 h21 h19 h7 h28 h26 h27
theorem c11170 (_x15 : p false 2 6) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c380 h _x6 _x5 _x17 _x12 _x7 t
  have h1 : ¬ p false 4 6 := fun t => c734 h _x6 _x5 _x17 _x12 _x13 t
  have h2 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 _x15
  have h3 : ¬ p false 1 3 := fun t => c378 h _x6 _x5 _x17 t _x7 _x15
  exact c10855 h _x18 _x4 h3 h2 h0 _x7 _x1 h1 _x12 _x13 _x6 _x5
theorem c11171 (_x14 : p false 2 5) (_x18 : p false 3 6) (_x5 : p false 0 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x13 : p false 2 4) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c10852 h _x18 _x7 _x5 _x2 t _x1 _x17 _x14 _x13 _x6)
  exact c732 h _x6 _x5 _x14 _x13 h0 _x18
theorem c11172 (_x18 : p false 3 6) (_x40 : p true 4 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p false 1 6 := fun t => c380 h _x6 _x5 _x17 _x12 _x7 t
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 1 5 := fun t => c370 h _x6 _x5 t _x7 _x12 _x18
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p false 2 6 := fun t => c11170 h t _x18 _x4 _x17 _x1 _x12 _x7 _x13 _x6 _x5
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c421 h h0 h3 h2 h7 t _x40
  have h9 : ¬ p true 0 2 := fun t => c461 h h0 t h7 h2 h5 _x40
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  exact c11171 h h10 _x18 _x5 _x6 h11 _x1 _x17 _x7 _x13
theorem c11173 (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11166 h t _x1 _x13 _x27 _x29)
  have h7 : ¬ p false 1 6 := fun t => c380 h h2 h4 h6 h5 h1 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 4 6 := fun t => c734 h h2 h4 h6 h5 _x13 t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : ¬ p false 0 4 := fun t => c706 h h2 t _x13 h5 h6 _x21
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p false 4 5 := fun t => c11169 h t _x21 _x1 _x13 _x27 _x29
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p false 3 6 := fun t => c11172 h t h16 h13 h6 _x1 h5 h1 _x13 h2 h4
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c163 h h14 h11 _x29 h18 t h12
  have h20 : ¬ p true 0 2 := fun t => c165 h t h11 _x29 h18 h10 h12
  have h21 : ¬ p true 2 3 := fun t => c183 h h14 h11 h8 h18 t h12
  have h22 : ¬ p true 5 6 := fun t => c513 h h14 h11 _x29 h18 t h16
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h24 : ¬ p true 0 3 := fun t => c11168 h h22 h21 h20 h19 t h18 h14 h8 h10 h11 h0 _x29
  have h25 : ¬ p false 0 3 := fun t => c10850 h h23 t h13 h7 h1 _x1 h9 h6 _x13 h2 h4
  exact c3 h h25 h24
theorem c11174 (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c11173 h t _x1 _x13 _x27 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11166 h t _x1 _x13 _x27 _x29)
  have h9 : ¬ p false 1 6 := fun t => c380 h h4 h6 h8 h7 h3 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h14 : ¬ p false 4 5 := fun t => c738 h h4 h6 t _x13 h7 h13
  have h15 : ¬ p false 1 5 := fun t => c370 h h4 h6 t h3 h7 h13
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c11172 h h13 h16 t h8 _x1 h7 h3 _x13 h4 h6)
  have h19 : ¬ p true 2 3 := fun t => c791 h h10 _x29 t h12 h16 h1
  have h20 : ¬ p false 1 4 := fun t => c130 h h6 h18 t h3 h7 h8
  have h21 : ¬ p false 2 6 := fun t => c712 h h6 h18 _x13 t h13 h8
  have h22 : ¬ p false 2 5 := fun t => c710 h h4 h18 _x13 t h8 h13
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h26 : ¬ p true 3 5 := fun t => c815 h h10 _x29 t h16 h12 h24
  have h27 : ¬ p true 3 4 := fun t => c805 h h17 _x29 t h12 h24 h1
  exact c3464 h h11 h23 h16 h19 _x39 h27 h26 h1 h10 h12 h24 h25
theorem c11175 (_x36 : ¬ p true 2 6) (_x19 : p false 4 5) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x28 : ¬ p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p false 1 6 := fun t => c380 h _x6 h1 _x17 _x12 h0 t
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p false 4 6 := fun t => c734 h _x6 h1 _x17 _x12 _x13 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 3 4 := fun t => c736 h _x6 h1 _x17 t _x13 h6
  have h8 : ¬ p false 1 4 := fun t => c498 h _x6 h1 _x19 t h0 h6
  have h9 : ¬ p false 0 3 := fun t => c694 h _x6 t _x17 _x19 _x13 h6
  have h10 : ¬ p false 0 4 := fun t => c724 h _x6 t _x19 _x17 _x12 h6
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h15 : ¬ p true 3 5 := fun t => c547 h h14 _x22 h3 _x42 t h11
  have h16 : ¬ p true 1 5 := fun t => c535 h h14 _x22 t _x42 _x39 h11
  have h17 : ¬ p true 4 5 := fun t => c521 h h13 _x22 h12 t _x42 _x39
  have h18 : ¬ p true 2 3 := fun t => c187 h h13 _x22 h3 h5 _x34 t
  exact c1556 h _x23 _x28 h18 _x36 _x26 h16 h15 h17
theorem c11176 (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11166 h t _x1 _x13 _x27 _x29)
  have h6 : ¬ p false 4 6 := fun t => c734 h h1 h3 h5 h4 _x13 t
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11174 h t _x1 _x13 _x27 _x29)
  have h10 : ¬ p true 0 2 := fun t => c165 h t h8 _x29 h9 h7 h0
  have h11 : ¬ p false 5 6 := fun t => c11173 h t _x1 _x13 _x27 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c380 h h1 h3 h5 h4 h14 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p false 3 6 := fun t => c738 h h1 h3 _x19 _x13 h4 t
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c11175 h t _x19 h10 h9 h12 h5 h8 h4 h13 _x13 h0 h1 h2)
  have h19 : ¬ p false 2 6 := fun t => c11138 h t h16 _x19 h8 h18 h5 _x13 h0 h1 h3
  have h20 : ¬ p true 0 4 := fun t => c163 h t h8 _x29 h9 h18 h0
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h22 : ¬ p false 1 4 := fun t => c130 h h3 h21 t h14 h4 h5
  have h23 : ¬ p false 1 3 := fun t => c134 h h3 h21 _x13 h14 t h5
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c1367 h _x1 h23 h22 t h19 h17 h6 h11)
  have h26 : ¬ p true 0 3 := fun t => c169 h t h8 h24 h0 h18 h9
  have h27 : ¬ p false 0 3 := fun t => c116 h h21 t h4 h14 h25 _x19
  exact c3 h h27 h26
theorem c11177 (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h1 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11166 h t _x1 _x13 _x27 _x29)
  have h9 : ¬ p false 1 6 := fun t => c380 h h4 h6 h8 h0 h2 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p false 5 6 := fun t => c11173 h t _x1 _x13 _x27 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c11174 h t _x1 _x13 _x27 _x29)
  have h14 : ¬ p false 4 5 := fun t => c11176 h t _x1 _x13 _x27 _x29
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c513 h t h7 _x29 h13 h12 h15
  have h17 : ¬ p true 2 3 := fun t => c791 h h10 _x29 t h3 h15 h12
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : ¬ p false 1 4 := fun t => c130 h h6 h18 t h2 h0 h8
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p true 0 3 := fun t => c521 h t h7 h20 h15 h12 h13
  have h22 : ¬ p true 2 5 := fun t => c825 h h20 _x29 h13 h12 t h3
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c939 h h21 h16 h5 _x27 h1 h17 h22 t)
  have h25 : ¬ p false 1 5 := fun t => c126 h h18 h23 h8 t h2 _x13
  have h26 : ¬ p true 1 5 := fun t => c819 h t _x29 h13 h24 h3 h15
  exact c10 h h25 h26
theorem c11178 (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11177 h t _x13 _x27 _x29)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p false 5 6 := fun t => c264 h h3 h4 h1 h5 h6 t
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 1 4 := fun t => c166 h h11 h4 t _x13 h5 h6
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c817 h h13 _x29 h10 h8 t h9
  have h15 : ¬ p false 1 5 := fun t => c370 h h11 h3 t h1 h5 h6
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p false 3 4 := fun t => c146 h h11 h4 h1 _x13 t h6
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p false 4 5 := fun t => c738 h h11 h3 t _x13 h5 h6
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h21 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 h10 t
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h23 : ¬ p true 1 6 := fun t => c11158 h t h18 h8 h20 h14 h10 _x22 h0 _x27 _x29
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p true 2 3 := fun t => c11159 h t h23 h16 _x39 h8 h20 h14 h21 h10 _x22 h9 _x29
  have h26 : ¬ p false 0 3 := fun t => c8093 h h4 t h24 h1 _x13 h11 _x17 h22 h5 h12 h6
  have h27 : ¬ p true 0 3 := fun t => c11160 h t h25 h23 h18 h13 h16 _x39 h8 h21 h10 _x22 h0 h9 _x27
  exact c3 h h26 h27
theorem c11179 (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 2 6 := fun t => c817 h _x30 _x29 _x38 _x42 t h0
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 2 3 := fun t => c827 h _x32 _x30 h0 t _x38 _x42
  have h4 : ¬ p true 2 5 := fun t => c803 h _x32 _x29 _x37 h0 t _x42
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c949 h _x22 t h2 _x27 _x28 h3 h4 h1)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c944 h _x22 t h2 _x27 _x28 h3 h4 h1)
  exact c561 h h6 h5 _x29 _x32 _x42 _x40
theorem c11180 (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 h1 t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11177 h t _x13 _x27 _x29)
  have h5 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p false 1 4 := fun t => c166 h h8 h4 t _x13 h0 h11
  have h13 : ¬ p false 4 5 := fun t => c738 h h8 h10 t _x13 h0 h11
  have h14 : ¬ p false 5 6 := fun t => c264 h h10 h4 h6 h0 h11 t
  have h15 : ¬ p false 3 4 := fun t => c146 h h8 h4 h6 _x13 t h11
  have h16 : ¬ p false 1 5 := fun t => c370 h h8 h10 t h6 h0 h11
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h22 : ¬ p true 0 1 := fun t => c11178 h t _x39 _x17 _x13 _x27 _x29
  have h23 : ¬ p true 1 6 := fun t => c11179 h t h22 h20 h19 h18 h17 h1 h5 _x27 _x29
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p false 0 4 := fun t => c182 h t h4 h24 h11 h0 _x13
  have h26 : ¬ p false 2 5 := fun t => c302 h h10 h4 h24 h11 h0 t
  have h27 : ¬ p false 0 3 := fun t => c8093 h h4 t h24 h6 _x13 h8 _x17 h3 h0 h12 h11
  have h28 : p true 0 4 := Classical.byContradiction (fun t => c4 h h25 t)
  have h29 : p true 2 5 := Classical.byContradiction (fun t => c14 h h26 t)
  have h30 : p true 0 3 := Classical.byContradiction (fun t => c3 h h27 t)
  exact c113 h h28 h30 _x29 h21 h29 h7
theorem c11181 (_x36 : ¬ p true 2 6) (_x19 : p false 4 5) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c11177 h t _x13 _x27 _x29)
  have h4 : ¬ p false 5 6 := fun t => c382 h h2 h3 h1 _x13 _x19 t
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c22 h h9 h3 h1 h7 t _x19
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p false 1 6 := fun t => c500 h h2 h9 _x19 _x13 h1 t
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c803 h h13 _x29 h11 h6 t h5
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c386 h h2 h3 h1 h15 _x19 t
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c11180 h t _x17 _x13 _x27 _x29)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h21 : ¬ p false 1 4 := fun t => c498 h h2 h9 _x19 t h1 h20
  have h22 : ¬ p false 1 5 := fun t => c410 h h2 h3 t _x19 _x13 h20
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  exact c3261 h _x27 h19 h6 h24 h23 h5 h18 h11 h13 _x36 h17 h14 _x29
theorem c11182 (_x19 : p false 4 5) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11177 h t _x13 _x27 _x29)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h3 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c34 h h8 h1 t h2 _x13 _x19
  have h10 : ¬ p false 5 6 := fun t => c382 h h6 h1 h4 _x13 _x19 t
  have h11 : ¬ p false 1 6 := fun t => c500 h h6 h8 _x19 _x13 h4 t
  have h12 : ¬ p false 3 4 := fun t => c22 h h8 h1 h4 h2 t _x19
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h16 : ¬ p true 2 5 := fun t => c803 h h14 _x29 h15 h5 t h13
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c386 h h6 h1 h4 h17 _x19 t
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c11181 h t _x19 _x17 _x13 _x27 _x29)
  have h21 : ¬ p true 1 4 := fun t => c817 h t _x29 h0 h13 h20 h5
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h23 : ¬ p false 2 6 := fun t => c398 h h6 h1 h22 _x19 h17 t
  have h24 : ¬ p false 0 3 := fun t => c5680 h _x19 h19 h15 h17 h14 h22 t h4 h2 h0
  exact c1722 h h24 h9 h12 _x17 h11 h23 h18 h10
theorem c11183 (_x21 : p false 5 6) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 4 5 := fun t => c11182 h t _x17 _x13 _x27 _x29
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c11180 h t _x17 _x13 _x27 _x29)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h4 _x29 h5 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c11177 h t _x13 _x27 _x29)
  have h9 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c264 h h14 h8 h10 h4 t _x21
  have h16 : ¬ p false 1 3 := fun t => c276 h h14 h8 t h4 h0 _x21
  have h17 : ¬ p false 4 6 := fun t => c384 h h14 h8 h10 _x13 t _x21
  have h18 : ¬ p false 1 4 := fun t => c396 h h14 h8 t _x13 h0 _x21
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h21 : ¬ p false 3 4 := fun t => c10600 h _x21 h16 h0 h15 _x17 h1 h17 t h18 h4 _x13 h14
  have h22 : ¬ p true 2 5 := fun t => c811 h _x32 _x29 h5 t h11 h19
  have h23 : ¬ p true 0 1 := fun t => c10684 h t _x32 h2 h19 h8 h7 h3 h5 h12 h14
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h26 : ¬ p false 1 5 := fun t => c10685 h t h24 h0 h1 h17 _x21 h18 h8 h4 h15 _x17 h25 _x13 h12
  have h27 : p true 1 5 := Classical.byContradiction (fun t => c10 h h26 t)
  have h28 : ¬ p true 2 3 := fun t => c859 h _x32 h27 h2 h11 t h3
  have h29 : p true 0 3 := Classical.byContradiction (fun t => c949 h h23 t h13 _x27 h9 h28 h22 _x36)
  exact c3225 h h29 h28 h9 h27 _x32 h5 h3 h20 h2 _x36 h19 h22 _x29
theorem c11184 (_x22 : p true 0 1) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c11183 h t _x32 _x36 _x17 _x13 _x27 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 4 5 := fun t => c11182 h t _x17 _x13 _x27 _x29
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c11180 h t _x17 _x13 _x27 _x29)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 h6 t
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c11177 h t _x13 _x27 _x29)
  have h10 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p true 3 4 := fun t => c11158 h _x32 t h1 h3 _x36 h6 _x22 h10 _x27 _x29
  have h16 : ¬ p true 4 6 := fun t => c10684 h _x22 _x32 h3 t h9 h8 h4 h6 h12 h14
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  exact c142 h h12 h9 h11 h5 h17 h18
theorem c11185 (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10571 h _x15 _x1 _x21 _x9 _x7 _x12 t _x13 _x6 _x5)
  have h2 : ¬ p true 4 6 := fun t => c5348 h _x9 _x15 _x40 _x1 _x13 t _x6 h0 _x12 _x38
  have h3 : ¬ p false 4 6 := fun t => c494 h _x6 _x5 h1 _x7 _x9 t
  exact c20 h h3 h2
theorem c11186 (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 4 5 := fun t => c11182 h t _x17 _x13 _x27 _x29
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c11180 h t _x17 _x13 _x27 _x29)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h4 _x29 h5 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c11177 h t _x13 _x27 _x29)
  have h9 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c11183 h t _x32 _x36 _x17 _x13 _x27 _x29
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c791 h _x32 _x29 t h11 h2 h16
  have h18 : ¬ p true 0 1 := fun t => c11184 h t _x32 _x36 _x17 _x13 _x27 _x29
  have h19 : ¬ p false 1 4 := fun t => c11185 h t h15 h0 h2 h5 h8 h4 h10 _x13 h12 h14
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t h13 h3 _x29 h19 _x17)
  have h22 : ¬ p true 2 5 := fun t => c825 h h20 _x29 h3 h16 t h11
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c8009 h t h16 h8 h21 h7 h13 h3 h9 _x13 _x29 h20 _x17)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c949 h h18 t h13 _x27 h9 h17 h22 _x36)
  exact c561 h h23 h24 _x29 _x32 h16 h2
theorem c11187 (_x21 : p false 5 6) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c264 h _x5 _x1 _x7 _x12 t _x21
  have h1 : ¬ p false 1 3 := fun t => c276 h _x5 _x1 t _x12 _x15 _x21
  have h2 : ¬ p false 4 6 := fun t => c384 h _x5 _x1 _x7 _x13 t _x21
  have h3 : ¬ p false 1 4 := fun t => c396 h _x5 _x1 t _x13 _x15 _x21
  exact c10603 h _x11 h1 _x19 h2 _x17 h0 _x21 h3 _x7 _x12 _x13 _x5
theorem c11188 (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c11182 h t _x17 _x13 _x27 _x29
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c11180 h t _x17 _x13 _x27 _x29)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 2 := fun t => c5792 h h3 _x29 h4 t
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c11177 h t _x13 _x27 _x29)
  have h8 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : ¬ p true 1 6 := fun t => c11186 h t _x36 _x17 _x13 _x27 _x29
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c11187 h t h16 h14 h0 _x17 h7 h3 h9 _x13 h13
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p false 1 4 := fun t => c11185 h t h17 h14 h1 h4 h7 h3 h9 _x13 h11 h13
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t h12 h2 _x29 h19 _x17)
  have h22 : ¬ p false 1 5 := fun t => c8011 h t h18 h12 h2 _x29 h19 _x17
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c8009 h t h18 h7 h21 h6 h12 h2 h8 _x13 _x29 h20 _x17)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  exact c2253 h h24 h12 h23 _x29 h10 _x27 _x36 h4 h2 h21 h18
theorem c11189 (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c324 h _x5 _x2 _x12 t _x11 _x21
  have h1 : ¬ p false 1 4 := fun t => c444 h _x5 _x2 _x13 t _x11 _x21
  exact c10603 h _x11 h0 _x19 _x20 _x17 _x18 _x21 h1 _x7 _x12 _x13 _x5
theorem c11190 (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h1 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 h7 t
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c11180 h t _x17 _x13 _x27 _x29)
  have h11 : ¬ p false 4 5 := fun t => c11182 h t _x17 _x13 _x27 _x29
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c11188 h t _x17 _x13 _x27 _x29)
  have h14 : ¬ p true 1 6 := fun t => c815 h t _x29 h7 h12 h3 h13
  have h15 : ¬ p true 1 5 := fun t => c819 h t _x29 h10 h13 h3 h12
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h18 : ¬ p false 3 6 := fun t => c370 h h4 h6 h17 h2 h0 t
  have h19 : ¬ p false 4 6 := fun t => c490 h h4 h6 h17 h2 _x13 t
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p false 5 6 := fun t => c11189 h t h19 h18 h16 h11 h9 _x17 h0 h2 _x13 h6
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c8011 h h17 h22 h5 h10 _x29 t _x17)
  have h24 : ¬ p true 3 4 := fun t => c3184 h h7 h22 h20 h10 h13 h12 t
  have h25 : ¬ p false 3 4 := fun t => c206 h h4 h9 h0 t h23 h16
  exact c16 h h25 h24
theorem c11191 (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11177 h t _x13 _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11190 h t _x13 _x27 _x29)
  have h2 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h6 : ¬ p false 5 6 := fun t => c262 h h4 h0 h3 h5 h1 t
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c380 h h4 h10 h1 h5 h3 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p false 3 4 := fun t => c26 h h10 h0 h3 _x13 t h1
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c803 h h12 _x29 h14 h8 t h7
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c266 h h4 h0 h3 h16 h1 t
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p false 1 4 := fun t => c46 h h10 h0 t _x13 h5 h1
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p false 4 6 := fun t => c734 h h4 h10 h1 h5 _x13 t
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h24 : ¬ p false 1 5 := fun t => c290 h h4 h0 t h1 h5 h23
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h24 t)
  have h26 : ¬ p true 2 3 := fun t => c829 h h25 h20 h8 t h18 h7
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c2173 h h9 h26 h15 h25 h2 t _x27 _x36 h14 h22 h7)
  have h28 : ¬ p true 0 3 := fun t => c585 h h27 t h18 h7 h25 h20
  exact c7341 h h7 h14 h28 h15 _x27 h27 h25 h18 _x36 h2 h8 _x29 h20
theorem c11192 (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c11151 h t _x13 _x27 _x29)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c11177 h t _x13 _x27 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11190 h t _x13 _x27 _x29)
  have h9 : ¬ p false 1 6 := fun t => c380 h h1 h3 h8 h6 h5 t
  have h10 : ¬ p false 5 6 := fun t => c262 h h1 h7 h5 h6 h8 t
  have h11 : ¬ p false 3 4 := fun t => c26 h h3 h7 h5 _x13 t h8
  have h12 : ¬ p false 1 4 := fun t => c46 h h3 h7 t _x13 h6 h8
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h16 : ¬ p true 2 5 := fun t => c803 h h13 _x29 h15 h0 t h14
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c266 h h1 h7 h5 h17 h8 t
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c11191 h t _x13 _x27 _x29)
  have h20 : ¬ p true 1 5 := fun t => c805 h t _x29 h15 h0 h19 h14
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h22 : ¬ p false 0 4 := fun t => c62 h t h7 h21 h8 h6 _x13
  have h23 : ¬ p false 2 6 := fun t => c290 h h1 h7 h21 h8 h6 t
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c1822 h h22 h12 h11 t h9 h23 h18 h10)
  have h26 : ¬ p true 0 3 := fun t => c233 h h24 t _x29 h13 h19 h0
  have h27 : ¬ p false 0 3 := fun t => c28 h t h7 h5 _x13 h25 h8
  exact c3 h h27 h26
theorem c11193 (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x8 : ¬ p false 1 3) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c464 h _x4 t _x15 _x21 _x10 _x9
  have h1 : ¬ p false 2 5 := fun t => c470 h _x6 _x4 _x9 _x10 t _x15
  have h2 : ¬ p false 0 3 := fun t => c584 h _x4 t _x18 _x21 _x10 _x9
  exact c1436 h h0 _x7 _x13 h1 h2 _x8 _x16 _x17
theorem c11194 (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p false 1 3 := fun t => c618 h h0 h1 _x19 _x9 t h2
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : ¬ p false 3 4 := fun t => c612 h h0 h1 h8 _x9 t h2
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p false 0 4 := fun t => c11193 h t h9 h8 h3 h2 _x21 _x7 h6 _x9 _x17 _x13 h0
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c31 h h12 h5 h4 t h7 h10
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c1903 h _x26 _x31 h13 _x40 _x27 _x36 _x39 t)
  have h16 : ¬ p true 0 3 := fun t => c187 h t h5 _x32 h15 _x34 _x33
  have h17 : ¬ p true 0 2 := fun t => c189 h t h5 _x32 h15 h10 _x33
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : ¬ p false 4 6 := fun t => c582 h h1 h18 h2 t _x9 h8
  have h21 : ¬ p false 1 6 := fun t => c332 h h18 h19 h14 h8 t h2
  exact c6777 h h2 _x1 h3 h20 h21 h18 _x21 h11 h19 h8 _x19 h9
theorem c11195 (_x10 : p false 1 5) (_x4 : p false 0 4) (_x8 : ¬ p false 1 3) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c612 h _x6 _x5 _x10 _x9 t _x18
  exact c11193 h _x4 h0 _x10 _x8 _x18 _x21 _x7 _x15 _x9 _x17 _x13 _x6
theorem c11196 (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 0 4 := fun t => c63 h t h1 _x31 _x38 h0 _x34
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p false 1 3 := fun t => c618 h h4 _x5 _x19 _x9 t h5
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 2 5 := fun t => c720 h _x5 h3 _x16 h5 h7 t
  have h9 : ¬ p false 0 2 := fun t => c658 h _x5 t h7 h5 _x16 _x19
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c1176 h _x1 h6 _x10 t h9 _x12 _x13 h8)
  have h13 : ¬ p true 3 4 := fun t => c65 h h11 h1 _x31 _x38 t _x34
  have h14 : ¬ p false 0 3 := fun t => c578 h _x5 t h5 h12 _x9 _x19
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1848 h h2 t h13 _x40 _x27 _x36 _x39 _x42)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  exact c49 h h16 h1 h15 _x34 h10 _x38
theorem c11197 (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p false 1 3 := fun t => c618 h h0 h1 _x19 _x9 t h2
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c11194 h t _x40 _x39 _x19 _x21 _x32 _x7 _x1 _x36 h6 _x9 _x17 _x13 _x34 _x27 _x26)
  have h9 : ¬ p true 4 6 := fun t => c855 h _x32 h8 h7 h6 _x34 t
  have h10 : ¬ p true 0 4 := fun t => c63 h t h4 h8 h7 h6 _x34
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : ¬ p false 1 5 := fun t => c11195 h t h12 h3 h2 _x21 _x7 h5 _x9 _x17 _x13 h0 h1
  have h14 : ¬ p false 3 4 := fun t => c11196 h t h13 h8 _x40 _x42 _x39 _x19 _x1 _x36 _x12 _x9 h7 _x13 _x34 _x27 h1
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c65 h t h4 h8 h7 h15 _x34
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c1137 h h16 t h10 _x26 _x36 _x39 h9 _x42)
  have h19 : ¬ p false 1 6 := fun t => c458 h h1 h17 h5 t _x9 _x19
  have h20 : ¬ p false 2 5 := fun t => c9378 h h2 h19 h13 _x17 h17 _x7 h0 h12 t _x1 _x19 h11
  have h21 : ¬ p true 2 5 := fun t => c61 h h18 h4 h8 t _x34 h15
  exact c14 h h20 h21
theorem c11198 (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c11197 h t _x42 _x39 _x19 _x21 _x32 _x7 _x1 _x36 _x12 h4 _x17 h3 h6 _x27 h7)
  have h9 : ¬ p true 0 3 := fun t => c29 h t h1 h0 h6 h8 h5
  have h10 : ¬ p true 0 2 := fun t => c45 h t h1 _x29 h5 h8 h6
  have h11 : ¬ p true 0 4 := fun t => c25 h t h1 h0 h2 h5 h8
  have h12 : ¬ p true 4 6 := fun t => c747 h _x32 h0 h2 h5 h8 t
  exact c1137 h h10 h9 h11 h7 _x36 _x39 h12 _x42
theorem c11199 (_x39 : ¬ p true 3 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c11198 h t _x39 _x19 _x21 _x32 _x7 _x1 _x36 _x12 _x17 _x27 _x29)
  have h10 : ¬ p true 3 4 := fun t => c755 h _x32 h0 h5 t h4 h9
  have h11 : ¬ p true 0 2 := fun t => c309 h t h1 _x32 h9 h4 h3
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  exact c658 h h7 h13 h2 h8 h12 _x19
theorem c11200 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c658 h _x5 t _x15 _x18 _x16 _x19
  have h1 : ¬ p false 2 5 := fun t => c720 h _x5 _x4 _x16 _x18 _x15 t
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  exact c305 h h2 _x22 _x32 _x39 _x38 h3
theorem c11201 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 1 3 := fun t => c618 h _x6 _x5 _x19 _x9 t _x18
  have h4 : ¬ p false 1 5 := fun t => c11195 h t _x4 h3 _x18 _x21 _x7 _x15 _x9 _x17 _x13 _x6 _x5
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c763 h h5 h0 _x34 t _x39 h2
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c11200 h t _x18 _x4 _x39 _x19 _x32 h1 _x15 h2 _x5
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c65 h t h1 h5 h2 h9 _x34
  have h11 : ¬ p true 2 5 := fun t => c853 h _x32 h5 t _x34 h9 _x39
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h14 : ¬ p false 1 6 := fun t => c458 h _x5 h12 _x15 t _x9 _x19
  exact c9378 h _x18 h14 h4 _x17 h12 _x7 _x6 _x4 h13 _x1 _x19 h7
theorem c11202 (_x10 : p false 1 5) (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 0 2 := fun t => c464 h _x4 t _x15 _x21 _x10 h2
  have h5 : ¬ p false 2 5 := fun t => c470 h h3 _x4 h2 _x10 t _x15
  have h6 : ¬ p false 0 3 := fun t => c8418 h _x17 _x21 h0 t _x16 _x10 _x29
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  exact c7390 h h4 h7 _x7 _x10 _x21 h5 h6 _x18 h0 h1 _x29 _x17
theorem c11203 (_x14 : p false 2 5) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c472 h _x5 _x4 _x9 t _x15 _x14
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c8352 h _x21 _x10 _x1 _x9 _x17 t _x18 _x16 h0 _x6 _x14 _x4)
  exact c688 h _x5 h1 _x16 _x20 _x15 _x14
theorem c11204 (_x16 : p false 3 4) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 0 4 := fun t => c183 h t h7 _x32 _x39 h6 h3
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c11201 h t h9 _x39 _x19 _x21 _x32 _x7 _x1 _x15 h5 _x17 h4 h3 h2 h1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p false 1 5 := fun t => c11202 h t _x16 h10 h9 _x21 _x7 _x15 _x17 _x27 _x29
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c763 h h14 h11 h3 t _x39 h12
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c11203 h t h16 h13 _x16 h10 h9 _x21 _x1 _x15 h5 _x17 h2 h1
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c305 h t h7 _x32 _x39 h12 h18
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c458 h h1 h20 _x15 t h5 _x19
  have h22 : ¬ p false 0 3 := fun t => c668 h t h20 _x15 _x21 _x19 _x16
  exact c1224 h _x1 _x7 h13 h21 h22 _x12 _x17 h10
theorem c11205 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11199 h t _x19 _x21 _x32 _x7 _x1 _x36 _x12 _x17 _x27 _x29)
  have h10 : ¬ p true 0 4 := fun t => c183 h t h0 _x32 h9 h2 h5
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c11201 h t h11 h9 _x19 _x21 _x32 _x7 _x1 h1 h4 _x17 h3 h5 h6 h8
  have h13 : ¬ p false 3 4 := fun t => c11204 h t h9 _x19 _x21 _x32 _x7 _x1 h1 _x12 _x17 _x27 _x29
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 0 2 := fun t => c185 h t h0 _x32 h9 h14 h5
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c458 h h8 h16 h1 t h4 _x19
  have h18 : ¬ p false 1 5 := fun t => c464 h h11 h16 h1 _x21 t h4
  exact c1222 h _x1 _x7 h18 h17 _x12 h13 _x17 h12
theorem c11206 (_x40 : p true 4 5) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 0 3 := fun t => c29 h t _x22 _x28 _x34 _x40 _x38
  have h2 : ¬ p true 3 6 := fun t => c759 h _x32 _x28 _x34 _x40 _x38 t
  have h3 : ¬ p true 5 6 := fun t => c791 h _x32 _x29 _x33 _x34 _x40 t
  have h4 : ¬ p true 0 2 := fun t => c45 h t _x22 _x29 _x38 _x40 _x34
  have h5 : ¬ p true 0 4 := fun t => c25 h t _x22 _x28 _x33 _x38 _x40
  have h6 : ¬ p true 4 6 := fun t => c747 h _x32 _x28 _x33 _x38 _x40 t
  exact c1137 h h4 h1 h5 h0 _x36 h2 h6 h3
theorem c11207 (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p true 4 5 := fun t => c11206 h t _x32 h0 h1 _x36 h3 h6 h7 _x29
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c11205 h h12 t _x32 _x7 _x1 _x36 _x12 _x17 _x27 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h7 t h14 h6
  have h16 : ¬ p true 3 4 := fun t => c755 h _x32 h0 h7 t h6 h14
  have h17 : ¬ p true 0 2 := fun t => c309 h t h1 _x32 h14 h6 h3
  have h18 : ¬ p true 1 4 := fun t => c827 h _x32 t h7 h3 h6 h14
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c1038 h h17 t h9 _x27 h18 h16 h11 h15)
  have h23 : ¬ p false 1 5 := fun t => c462 h h10 h21 h2 h19 h5 t
  have h24 : ¬ p false 1 6 := fun t => c458 h h10 h21 h2 t h5 h12
  have h25 : ¬ p false 3 6 := fun t => c658 h h10 h21 h2 t h20 h12
  have h26 : ¬ p true 2 5 := fun t => c307 h h22 h1 _x32 h14 t h3
  have h27 : p false 0 3 := Classical.byContradiction (fun t => c1224 h _x1 _x7 h23 h24 t _x12 _x17 h25)
  have h28 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h26)
  exact c686 h h8 h27 h20 h12 h28 h2
theorem c11208 (_x31 : p true 1 5) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c63 h t _x22 _x31 _x38 _x33 _x34
  have h1 : ¬ p true 3 4 := fun t => c65 h _x23 _x22 _x31 _x38 t _x34
  have h2 : ¬ p true 1 4 := fun t => c93 h _x24 _x23 _x34 t _x31 _x38
  exact c1851 h h0 h2 h1 _x40 _x27 _x32 _x36 _x39
theorem c11209 (_x39 : ¬ p true 3 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x32 : ¬ p true 1 6) (_x7 : ¬ p false 1 2) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h6 _x29 t _x17)
  have h8 : ¬ p false 0 2 := fun t => c458 h h3 t h4 h5 h7 _x19
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c45 h h9 _x22 _x29 h0 t h1
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p false 1 3 := fun t => c618 h h11 h3 _x19 h7 t h12
  have h14 : ¬ p false 0 3 := fun t => c578 h h3 t h12 h5 h7 _x19
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c11208 h t h15 _x39 h10 h9 _x32 _x22 _x36 _x33 h0 h1 _x27
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c1906 h h2 h16 t h10 _x27 _x32 _x36 _x39)
  have h19 : ¬ p false 0 4 := fun t => c11195 h h17 t h13 h12 _x21 _x7 h4 h7 _x17 h6 h11 h3
  have h20 : ¬ p true 0 4 := fun t => c43 h t _x22 _x29 h0 h18 h1
  exact c4 h h19 h20
theorem c11210 (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x8 : ¬ p false 1 3) (_x18 : p false 3 6) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x32 : ¬ p true 1 6) (_x7 : ¬ p false 1 2) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 2 5 := fun t => c472 h _x5 h4 _x9 h0 h1 t
  have h6 : ¬ p false 1 5 := fun t => c11195 h t h4 _x8 _x18 _x21 _x7 h1 _x9 _x17 _x13 h3 _x5
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : ¬ p true 3 4 := fun t => c61 h _x24 _x22 h8 h7 _x34 t
  have h10 : ¬ p true 1 4 := fun t => c49 h _x24 _x22 t _x34 h7 h2
  exact c1850 h _x25 h10 h9 _x40 _x27 _x32 _x36 _x42
theorem c11211 (_x25 : p true 0 4) (_x39 : p true 3 6) (_x32 : ¬ p true 1 6) (_x28 : p true 1 2) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c7587 h _x33 _x36 _x27 t h1 _x25 _x22 _x32 _x39 h0 _x28 _x38)
  exact c43 h _x25 _x22 _x29 _x38 h2 h0
theorem c11212 (_x18 : p false 3 6) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x32 : ¬ p true 1 6) (_x7 : ¬ p false 1 2) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 1 3 := fun t => c618 h h1 _x5 _x19 _x9 t _x18
  have h3 : ¬ p false 0 3 := fun t => c578 h _x5 t _x18 h0 _x9 _x19
  have h4 : ¬ p true 0 3 := fun t => c11210 h _x25 t h2 _x18 _x42 _x40 _x21 _x32 _x7 _x22 _x36 _x9 _x17 _x13 _x34 _x27 _x5
  exact c3 h h3 h4
theorem c11213 (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 3 4 := fun t => c11202 h _x10 t _x18 _x4 _x21 _x7 _x15 _x17 _x27 _x29
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c7390 h _x2 h0 _x7 _x10 _x21 _x14 t _x18 h1 h2 _x29 _x17)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c1432 h _x2 _x7 h2 _x14 t h5 _x17 _x18)
  exact c550 h h4 h6 h7 h3 _x19 _x21
theorem c11214 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x32 : ¬ p true 1 6) (_x7 : ¬ p false 1 2) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c458 h h8 t h2 h0 h4 _x19
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c45 h h10 _x22 _x29 h5 t h6
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c11209 h t _x19 _x21 _x32 _x7 _x22 _x36 _x33 _x17 _x27 _x29)
  have h13 : ¬ p true 4 6 := fun t => c165 h h10 _x22 _x29 h12 t h6
  have h14 : ¬ p true 5 6 := fun t => c7930 h _x22 _x27 h7 h10 h13 t h11 _x33 h12 _x29 h5
  have h15 : ¬ p true 0 4 := fun t => c11211 h t h12 _x32 h1 _x22 _x36 _x33 h5 _x27 _x29
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c472 h h8 h16 h4 h0 h2 t
  have h18 : ¬ p false 3 6 := fun t => c11212 h t h15 h14 h11 _x19 _x21 _x32 _x7 _x22 _x36 h4 _x17 h3 h6 _x27 h8
  have h19 : ¬ p false 1 5 := fun t => c11213 h t h18 h17 h16 h9 _x19 _x21 _x7 h2 _x17 _x27 _x29
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c65 h h10 _x22 h20 h5 t h6
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c1850 h h15 t h21 h11 _x27 _x32 _x36 h14)
  have h24 : ¬ p false 0 3 := fun t => c564 h h8 t h22 h4 h0 _x21
  exact c7389 h _x36 h17 _x32 h13 h24 h18 h1 h3 _x29 h23 _x17
theorem c11215 (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c45 h t _x22 _x29 _x38 _x40 _x34
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c1140 h h0 _x24 _x25 h1 _x32 _x36 _x39 t)
  exact c11159 h _x33 _x32 _x31 _x39 h2 _x40 _x36 h0 _x38 _x22 _x34 _x29
theorem c11216 (_x21 : p false 5 6) (_x32 : ¬ p true 1 6) (_x7 : ¬ p false 1 2) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : ¬ p false 4 5 := fun t => c11214 h t _x21 _x32 _x7 _x22 _x36 _x33 _x17 _x27 _x29
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c29 h t _x22 h0 h5 h8 h4
  have h10 : ¬ p true 0 2 := fun t => c45 h t _x22 _x29 h4 h8 h5
  have h11 : ¬ p true 0 4 := fun t => c25 h t _x22 h0 _x33 h4 h8
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : ¬ p false 1 5 := fun t => c464 h h13 h12 h1 _x21 t h3
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c11215 h t h15 h11 h9 h8 _x32 _x22 _x36 _x33 h4 h5 _x29)
  have h17 : ¬ p true 5 6 := fun t => c761 h _x29 h0 h5 h8 t h16
  have h18 : ¬ p true 4 6 := fun t => c763 h h15 h0 h5 t h16 h4
  exact c1139 h h10 h9 h11 h6 _x32 _x36 h18 h17
theorem c11217 (_x19 : p false 4 5) (_x32 : ¬ p true 1 6) (_x7 : ¬ p false 1 2) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 5 6 := fun t => c11216 h t _x32 _x7 _x22 _x36 _x33 _x17 _x27 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c765 h _x29 h2 h1 t h4 h0
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h8 _x29 t _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c458 h h12 t h7 h6 h9 _x19
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c45 h h14 _x22 _x29 h0 t h1
  have h16 : ¬ p true 3 6 := fun t => c7930 h _x22 _x27 h11 h14 h5 h4 h15 _x33 t _x29 h0
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c618 h h10 h12 _x19 h9 t h17
  have h19 : ¬ p false 0 3 := fun t => c578 h h12 t h17 h6 h9 _x19
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p true 1 5 := fun t => c11208 h t h20 h16 h15 h14 _x32 _x22 _x36 _x33 h0 h1 _x27
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c1906 h h11 h21 t h15 _x27 _x32 _x36 h16)
  have h24 : ¬ p false 3 4 := fun t => c612 h h10 h12 h22 h9 t h17
  have h25 : ¬ p true 0 4 := fun t => c43 h t _x22 _x29 h0 h23 h1
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c1436 h h13 _x7 h8 t h19 h18 h24 _x17)
  have h27 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h25)
  exact c472 h h12 h27 h9 h6 h7 h26
theorem c11218 (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 1 6 := fun t => c11207 h t _x7 _x1 _x36 _x12 _x17 _x27 _x29
  have h7 : ¬ p false 5 6 := fun t => c11216 h t h6 _x7 h0 _x36 h1 _x17 _x27 _x29
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c765 h _x29 h5 h3 t h8 h2
  have h10 : ¬ p false 4 5 := fun t => c11217 h t h6 _x7 h0 _x36 h1 _x17 _x27 _x29
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c29 h t h0 h5 h3 h11 h2
  have h13 : ¬ p true 0 2 := fun t => c45 h t h0 _x29 h2 h11 h3
  have h14 : ¬ p true 0 4 := fun t => c25 h t h0 h5 h1 h2 h11
  have h15 : ¬ p true 3 6 := fun t => c761 h _x29 h5 h3 h11 h8 t
  exact c1141 h h13 h12 h14 h4 h6 _x36 h15 h9
theorem c11219 (_x32 : p true 1 6) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c45 h t _x22 _x29 _x38 _x40 _x34
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c791 h _x32 _x29 _x33 _x34 _x40 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c468 h h3 t _x9 _x7 _x15 h5
  have h7 : ¬ p false 4 6 := fun t => c432 h h3 h1 _x7 _x9 t h5
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h10 : ¬ p true 3 6 := fun t => c183 h h8 _x22 _x32 t _x33 _x34
  have h11 : ¬ p true 1 5 := fun t => c63 h h8 _x22 t _x38 _x33 _x34
  have h12 : ¬ p true 0 3 := fun t => c187 h t _x22 _x32 h9 _x34 _x33
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  exact c368 h h3 h15 h13 _x15 _x7 h14
theorem c11220 (_x21 : p false 5 6) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c498 h h5 h7 t h3 _x7 _x15
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c11219 h t h9 _x7 _x22 _x15 h4 h3 h1 h0 _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c45 h t _x22 _x29 h1 h9 h0
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c468 h h7 t h3 _x7 _x15 _x21
  have h15 : ¬ p false 4 6 := fun t => c432 h h7 h13 _x7 h3 t _x21
  have h16 : ¬ p false 1 3 := fun t => c312 h h7 h13 _x7 t _x18 _x21
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c1633 h t h16 _x12 _x17 h14 h2 h8 h15)
  have h19 : ¬ p true 2 5 := fun t => c43 h h17 _x22 _x29 h1 t h0
  have h20 : ¬ p false 2 5 := fun t => c366 h h7 h18 _x18 h11 _x7 t
  exact c14 h h20 h19
theorem c11221 (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c11218 h t _x1 _x36 _x12 _x17 _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c498 h h8 h10 t h3 h7 h5
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c11219 h t h12 h7 h6 h5 h4 h3 h1 h0 _x29
  have h14 : ¬ p true 0 2 := fun t => c45 h t h6 _x29 h1 h12 h0
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h17 : ¬ p false 5 6 := fun t => c11220 h t h16 h7 h6 h5 _x12 _x17 _x27 _x29
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 1 5 := fun t => c11159 h h4 h13 t _x39 h18 h12 _x36 h14 h1 h6 h0 _x29
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : ¬ p false 0 3 := fun t => c368 h h10 t h16 h5 h7 h20
  have h22 : ¬ p false 4 6 := fun t => c462 h h10 h15 h5 t h3 h20
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h22 t)
  have h25 : ¬ p true 1 2 := fun t => c29 h h23 h6 t h0 h12 h1
  have h26 : ¬ p true 1 4 := fun t => c525 h h23 h6 t h24 h18 h1
  have h27 : ¬ p true 0 4 := fun t => c509 h t h6 _x29 h1 h18 h24
  exact c893 h h14 h27 h9 _x27 h25 h26 h19 h13
theorem c11222 (_x21 : p false 5 6) (_x7 : p false 1 2) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c498 h h4 h6 t h3 _x7 _x15
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c45 h t _x22 _x29 h0 h8 h1
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c468 h h6 t h3 _x7 _x15 _x21
  have h12 : ¬ p false 4 6 := fun t => c432 h h6 h10 _x7 h3 t _x21
  have h13 : ¬ p false 3 6 := fun t => c11220 h _x21 t _x7 _x22 _x15 _x12 _x17 _x27 _x29
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c1618 h t _x12 _x17 h13 h11 h2 h7 h12)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c1613 h t _x12 _x17 h13 h11 h2 h7 h12)
  exact c348 h h6 h14 h15 _x7 _x15 _x21
theorem c11223 (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c11218 h t _x1 _x36 _x12 _x17 _x27 _x29)
  have h11 : ¬ p false 4 5 := fun t => c498 h h6 h8 t h3 h10 h0
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c45 h t h9 _x29 h4 h12 h5
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p true 1 6 := fun t => c11219 h t h12 h10 h9 h0 h1 h3 h4 h5 _x29
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c11221 h t _x1 _x36 _x12 _x17 _x27 _x29)
  have h18 : ¬ p false 5 6 := fun t => c11222 h t h10 h9 h0 _x12 _x17 _x27 _x29
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c761 h _x29 t h5 h12 h19 h17
  have h21 : ¬ p true 0 4 := fun t => c513 h t h9 _x29 h17 h19 h12
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h21)
  have h23 : ¬ p false 2 5 := fun t => c472 h h8 h22 h3 h16 h0 t
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h25 : ¬ p true 1 4 := fun t => c825 h t _x29 h17 h19 h24 h5
  have h26 : p true 1 5 := Classical.byContradiction (fun t => c893 h h13 h21 h7 _x27 h20 h25 t h15)
  have h27 : ¬ p true 0 3 := fun t => c67 h t h9 h26 h12 h5 h1
  have h28 : ¬ p true 4 6 := fun t => c793 h h26 _x29 h1 h5 t h19
  have h29 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h27)
  have h30 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h28)
  have h31 : ¬ p false 3 6 := fun t => c248 h h22 h29 t h0 h10 h3
  have h32 : ¬ p false 3 4 := fun t => c200 h h29 h14 h10 h16 h30 t
  have h33 : ¬ p false 1 3 := fun t => c224 h h29 h14 h0 h30 h3 t
  have h34 : ¬ p false 1 5 := fun t => c488 h h8 h22 h30 h0 h10 t
  exact c1662 h h33 _x12 h32 h31 h34 h23 h11 h18
theorem c11224 (_x18 : p false 3 6) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c630 h _x5 _x2 _x12 _x18 t _x19
  have h1 : ¬ p false 0 4 := fun t => c632 h t _x2 _x12 _x18 _x21 _x19
  exact c1280 h _x1 _x7 _x8 _x11 h1 _x13 _x16 h0
theorem c11225 (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c680 h _x4 t _x12 _x15 _x21 _x19
  have h1 : ¬ p false 1 5 := fun t => c464 h _x4 _x2 _x15 _x21 t _x9
  exact c1223 h _x1 _x7 h1 _x11 h0 _x16 _x17 _x18
theorem c11226 (_x19 : p false 4 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h0 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c82 h h9 h2 _x12 t h5 _x19
  have h11 : ¬ p false 3 4 := fun t => c740 h h7 h9 _x19 t _x12 _x15
  have h12 : ¬ p false 1 6 := fun t => c458 h h9 h2 _x15 t h5 _x19
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : ¬ p true 5 6 := fun t => c755 h h14 h3 h6 h13 h0 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c11224 h t h16 h12 h11 h10 _x19 h2 _x12 _x1 _x7 h4 h9
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p false 0 4 := fun t => c11225 h t h17 h16 h12 h11 _x19 h2 _x12 _x1 _x7 _x15 h5 _x17
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c1280 h _x1 _x7 h10 h12 h19 h4 h11 t)
  have h22 : ¬ p false 0 3 := fun t => c7849 h _x19 h21 h20 _x15 h13 _x12 t h3 h7 _x29
  have h23 : ¬ p true 0 3 := fun t => c247 h h20 t h18 h14 h3 h6
  exact c3 h h22 h23
theorem c11227 (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c11223 h _x1 _x36 t _x17 _x27 _x29)
  have h4 : ¬ p false 4 5 := fun t => c11226 h t h3 _x1 _x7 h2 _x17 _x27 _x29
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 3 6 := fun t => c759 h _x32 h1 h0 h5 h6 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 0 3 := fun t => c29 h t h9 h1 h0 h5 h6
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c5792 h h3 _x29 h6 t
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h14 _x29 t _x17)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h17 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h20 : ¬ p false 3 4 := fun t => c716 h h18 h19 t h3 h2 _x21
  have h21 : ¬ p false 1 6 := fun t => c208 h h19 h13 h3 h8 t h15
  have h22 : ¬ p false 1 3 := fun t => c252 h h16 h19 h15 t h3 h2
  have h23 : ¬ p false 1 5 := fun t => c11195 h t h19 h22 h8 _x21 _x7 h2 h15 _x17 h14 h16 h18
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c1262 h _x7 h22 h23 h21 h14 h20 h4 t)
  have h26 : ¬ p true 5 6 := fun t => c755 h _x32 h1 h0 h24 h6 t
  have h27 : ¬ p false 2 5 := fun t => c7505 h h25 h3 h11 h23 h18 t h13 h4 _x21 h8 h14 h16
  have h28 : p true 4 6 := Classical.byContradiction (fun t => c1137 h h12 h10 _x25 h17 _x36 h7 t h26)
  have h29 : p true 2 5 := Classical.byContradiction (fun t => c14 h h27 t)
  exact c811 h _x32 _x29 h6 h29 h0 h28
theorem c11228 (_x32 : p true 1 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c11223 h _x1 _x36 t _x17 _x27 _x29)
  have h6 : ¬ p false 4 5 := fun t => c11226 h t h5 _x1 _x7 h4 _x17 _x27 _x29
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c29 h t h2 h1 h0 h7 h3
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 h3 t
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p true 3 6 := fun t => c759 h _x32 h1 h0 h7 h3 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c11227 h t _x32 _x21 _x1 _x7 _x36 _x17 _x27 _x29)
  have h19 : ¬ p true 2 5 := fun t => c43 h h18 h2 _x29 h3 t h0
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c7512 h h5 t h15 h20 h11 h6 h7 _x21 h17 h1 h12 h13 h3
  have h22 : ¬ p false 4 6 := fun t => c7518 h h9 h20 h5 h21 t h11 h6 _x21 h17 h1 h12 h13 _x29 h3
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c7508 h t h5 h9 h21 h15 h20 h4 h11 h6 _x21 h17 h12 h13)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c7509 h t h5 h12 h21 h22 h9 h15 _x1 h20 h4 h6 _x21)
  exact c716 h h15 h23 h24 h5 h4 _x21
theorem c11229 (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c11223 h _x1 _x36 t _x17 _x27 _x29)
  have h6 : ¬ p false 4 5 := fun t => c11226 h t h5 _x1 _x7 h4 _x17 _x27 _x29
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c29 h t h2 h1 h0 h7 h3
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 h3 t
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h12 _x29 t _x17)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p true 1 6 := fun t => c11228 h t _x21 _x1 _x7 _x36 _x17 _x27 _x29
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c206 h h14 h11 h5 t h13 h18
  have h20 : ¬ p false 1 5 := fun t => c360 h h16 h9 h5 h4 h18 t
  have h21 : ¬ p false 0 4 := fun t => c240 h t h9 h5 h4 h18 h13
  have h22 : ¬ p false 1 3 := fun t => c324 h h16 h11 h5 t h18 _x21
  exact c7503 h h22 _x1 h19 h21 h5 h9 h20 h16 h6 _x21 h12
theorem c11230 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c202 h _x6 _x2 _x12 t _x9 _x20
  have h1 : ¬ p false 1 6 := fun t => c206 h _x6 _x2 _x12 _x16 _x9 t
  have h2 : ¬ p false 2 5 := fun t => c730 h _x6 _x5 t _x12 _x16 _x20
  exact c1327 h _x1 _x7 h0 h1 h2 _x17 _x19 _x21
theorem c11231 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c11223 h _x1 _x36 t _x17 _x27 _x29)
  have h10 : ¬ p true 0 2 := fun t => c5792 h h9 _x29 h4 t
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c11226 h t h9 _x1 _x7 h1 _x17 _x27 _x29
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p false 5 6 := fun t => c11229 h t _x1 _x7 _x36 _x17 _x27 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c761 h _x29 h0 h5 h13 h15 t
  have h17 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h5 t h15 h4
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : ¬ p false 1 3 := fun t => c202 h h6 h11 h9 t h3 h19
  have h21 : ¬ p false 1 5 := fun t => c462 h h8 h11 h1 h19 h3 t
  have h22 : ¬ p false 3 4 := fun t => c11230 h t h19 h14 h12 h11 h9 _x1 _x7 h3 _x17 h6 h8
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c1286 h _x1 _x7 h20 h21 t h2 h22 h12)
  have h24 : ¬ p false 1 6 := fun t => c208 h h23 h11 h9 h18 t h3
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c5359 h t h20 h12 _x1 h24 h23 h1 h19 h14 _x7 h9)
  exact c728 h h8 h23 h19 h18 h9 h25
theorem c11232 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c516 h _x5 _x1 _x9 t _x18 _x21
  have h1 : ¬ p false 0 3 := fun t => c520 h t _x1 _x9 _x19 _x21 _x18
  have h2 : ¬ p false 1 3 := fun t => c618 h _x6 _x5 _x19 _x9 t _x18
  exact c1436 h _x2 _x7 _x13 _x14 h1 h2 h0 _x17
theorem c11233 (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c853 h _x32 _x31 _x35 _x34 t _x39
  have h1 : ¬ p true 0 3 := fun t => c333 h t _x23 _x35 _x31 _x32 _x39
  exact c1043 h _x22 h1 _x26 _x27 _x30 h0 _x40 _x41
theorem c11234 (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c7390 h _x2 h0 _x7 _x10 _x21 _x14 t _x18 h1 h2 _x29 _x17)
  have h6 : ¬ p false 3 4 := fun t => c8418 h _x17 _x21 h1 h5 t _x10 _x29
  have h7 : ¬ p false 1 3 := fun t => c550 h h4 h5 t h3 _x19 _x21
  exact c1432 h _x2 _x7 h2 _x14 h7 h6 _x17 _x18
theorem c11235 (_x32 : p true 1 6) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c763 h _x31 _x28 _x34 t _x39 _x38
  have h1 : ¬ p true 4 5 := fun t => c759 h _x32 _x28 _x34 t _x38 _x39
  have h2 : ¬ p true 0 1 := fun t => c305 h _x23 t _x32 _x39 _x38 _x35
  have h3 : ¬ p true 1 4 := fun t => c831 h _x32 t _x34 _x35 _x38 _x39
  exact c11233 h _x31 h3 h2 h1 h0 _x32 _x39 _x23 _x35 _x34 _x27 _x26
theorem c11236 (_x16 : p false 3 4) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c502 h _x6 _x1 t _x16 _x19 _x21
  have h1 : ¬ p false 0 3 := fun t => c548 h t _x1 _x11 _x21 _x19 _x16
  exact c1434 h _x2 _x7 _x13 _x14 h1 h0 _x17 _x18
theorem c11237 (_x21 : p false 5 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h0 _x29 t _x17)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 5 := fun t => c398 h h2 _x1 h1 _x19 t _x15
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c400 h t _x1 h1 _x19 _x21 _x15
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p false 3 6 := fun t => c11232 h t h10 _x21 h3 _x19 _x1 _x7 h1 _x17 h0 h2 h9
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p false 1 5 := fun t => c11234 h t h12 h10 _x21 h3 _x19 _x7 _x17 _x27 _x29
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c11235 h t h15 h13 h11 h4 h5 h6 h7 _x27 h8
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c11236 h t h17 h12 h10 _x21 h3 _x19 _x1 _x7 _x17 h0 h2
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c1432 h h10 _x7 h0 h3 t h18 _x17 h12)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1433 h h10 _x7 h0 h3 t h18 _x17 h12)
  exact c550 h h2 h20 h19 h1 _x19 _x21
theorem c11238 (_x32 : p true 1 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h1 t _x42 h0
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : ¬ p true 4 5 := fun t => c791 h _x32 _x29 _x33 h1 t _x42
  have h7 : ¬ p true 3 4 := fun t => c755 h _x32 _x28 h1 t h0 _x42
  have h8 : ¬ p true 1 4 := fun t => c827 h _x32 t h1 _x33 h0 _x42
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : ¬ p true 3 6 := fun t => c3743 h h0 h7 _x28 h2 h8 _x33 t _x29 _x35 h6 _x42 _x32
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c172 h t _x1 h4 h9 h11 _x15
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c309 h h13 t _x32 _x42 h0 _x33
  have h15 : ¬ p true 0 3 := fun t => c321 h t h13 _x28 _x32 _x42 h0
  exact c1043 h h14 h15 h5 _x27 h8 h7 h6 h2
theorem c11239 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c618 h _x6 _x5 _x19 _x9 t _x18
  have h1 : ¬ p false 3 4 := fun t => c538 h _x5 _x1 _x11 _x18 t _x19
  have h2 : ¬ p false 0 3 := fun t => c578 h _x5 t _x18 _x11 _x9 _x19
  exact c1436 h _x2 _x7 _x13 _x14 h2 h0 h1 _x17
theorem c11240 (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c317 h t _x23 _x28 _x31 _x42 _x39
  have h1 : ¬ p true 3 4 := fun t => c757 h _x31 _x28 _x34 t _x39 _x42
  exact c1043 h _x22 h0 _x26 _x27 _x30 h1 _x40 _x41
theorem c11241 (_x16 : p false 3 4) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c620 h _x6 _x5 _x19 _x16 t _x11
  have h1 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 _x19 _x10 _x11
  exact c1434 h _x2 _x7 _x13 _x14 h1 h0 _x17 _x18
theorem c11242 (_x19 : p false 4 5) (_x33 : p true 2 3) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11231 h t _x7 _x36 _x17 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c398 h h7 h0 h4 _x19 t h2
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p false 5 6 := fun t => c11237 h t _x19 h0 _x7 h2 _x17 _x27 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c765 h _x29 h1 h6 t h13 h5
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p true 1 6 := fun t => c11238 h t h13 h11 _x33 h0 h1 h2 _x17 _x27 _x29
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p true 0 1 := fun t => c11217 h _x19 h16 _x7 t _x36 _x33 _x17 _x27 _x29
  have h19 : ¬ p false 0 2 := fun t => c458 h h9 t h2 h17 h4 _x19
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p false 3 6 := fun t => c11239 h t h19 h17 h10 _x19 h0 _x7 h4 _x17 h3 h7 h9
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h23 : ¬ p true 4 5 := fun t => c761 h _x29 h1 h6 t h13 h22
  have h24 : ¬ p true 1 4 := fun t => c825 h t _x29 h22 h13 h11 h6
  have h25 : ¬ p true 1 5 := fun t => c11240 h t h24 h23 h22 h20 h18 h14 h13 h1 h6 _x27 h8
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h25)
  have h27 : ¬ p false 3 4 := fun t => c11241 h t h26 h21 h19 h17 h10 _x19 _x7 _x17 h3 h7 h9
  have h28 : p false 1 3 := Classical.byContradiction (fun t => c1432 h h19 _x7 h3 h10 t h27 _x17 h21)
  have h29 : p false 0 3 := Classical.byContradiction (fun t => c1433 h h19 _x7 h3 h10 t h27 _x17 h21)
  exact c554 h h7 h29 h28 h26 _x19 h15
theorem c11243 (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h _x13 _x29 t _x17)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p true 0 4 := fun t => c73 h t h9 h4 _x29 h6 _x40
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c1142 h _x22 t h10 h7 _x36 _x39 _x41 _x42)
  have h13 : ¬ p false 1 3 := fun t => c588 h h8 h11 h5 t h2 h3
  have h14 : ¬ p false 0 3 := fun t => c10300 h h12 _x40 t h9 h1 h5 h3 h2 h4 h0 _x29
  exact c1436 h _x2 _x7 _x13 _x14 h14 h13 _x16 _x17
theorem c11244 (_x32 : p true 1 6) (_x33 : p true 2 3) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c11242 h t _x33 _x7 _x36 _x17 _x27 _x29
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11231 h t _x7 _x36 _x17 _x27 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h5 _x29 t _x17)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c791 h _x32 _x29 _x33 h8 h1 t
  have h12 : ¬ p true 0 1 := fun t => c11206 h h1 _x32 h3 t _x36 _x33 h7 h8 _x29
  have h13 : ¬ p true 3 6 := fun t => c759 h _x32 h3 h8 h1 h7 t
  have h14 : ¬ p true 4 6 := fun t => c747 h _x32 h3 _x33 h7 h1 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h18 : ¬ p false 3 4 := fun t => c516 h h10 h2 h6 t h16 h15
  have h19 : ¬ p false 2 5 := fun t => c402 h h10 h2 h6 h17 h4 t
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c11243 h t h19 h18 h14 h13 h12 h11 h1 _x7 _x36 _x17 h5 _x29)
  have h23 : ¬ p false 1 5 := fun t => c462 h h10 h22 h4 h17 h6 t
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3171 h h12 h9 t h11 h13 _x33 h24 h1 _x36 h14 _x29)
  have h26 : ¬ p true 0 2 := fun t => c81 h h25 t h3 h24 h1 h20
  have h27 : ¬ p true 0 4 := fun t => c127 h t h25 h7 h24 h3 h8
  exact c7479 h _x32 h26 h12 h27 h9 h21 h1 h11 h3 h8 _x29 h7
theorem c11245 (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c11244 h t _x33 _x7 _x36 _x17 _x27 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p false 4 5 := fun t => c11242 h t _x33 _x7 _x36 _x17 _x27 _x29
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : ¬ p true 0 4 := fun t => c73 h t h11 h7 _x29 h8 h10
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c472 h h3 h13 h5 h1 h6 t
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h17 : ¬ p true 0 1 := fun t => c45 h h11 t _x29 h8 h10 h16
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c11231 h t _x7 _x36 _x17 _x27 _x29)
  have h20 : ¬ p false 3 4 := fun t => c516 h h3 h19 h5 t h18 _x21
  have h21 : ¬ p false 1 3 := fun t => c588 h h3 h13 h5 t h18 _x21
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c1436 h _x2 _x7 h4 h14 t h21 h20 _x17)
  have h24 : ¬ p true 0 3 := fun t => c10300 h t h10 h23 h11 h22 h5 _x21 h18 h7 h15 _x29
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c5072 h _x36 h15 _x39 h22 t h17 h12 h24 h7 h2 h8)
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c1146 h h17 h24 h12 h2 h0 _x36 _x39 t)
  exact c765 h _x29 h7 h16 h26 h25 h8
theorem c11246 (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 1 6 := fun t => c11244 h t h1 _x7 _x36 _x17 _x27 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p false 4 5 := fun t => c11242 h t h1 _x7 _x36 _x17 _x27 _x29
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h8 _x29 t _x17)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h16 : ¬ p true 0 4 := fun t => c73 h t h15 h6 _x29 h10 h5
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p false 2 5 := fun t => c472 h h14 h17 h9 h3 h7 t
  have h19 : ¬ p false 5 6 := fun t => c11245 h t _x2 _x39 h1 _x7 _x36 _x17 _x27 _x29
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c1532 h _x2 _x7 _x12 h8 t _x17 h4 h19)
  have h22 : ¬ p true 4 6 := fun t => c765 h _x29 h6 h11 t h20 h10
  have h23 : ¬ p false 3 4 := fun t => c612 h h12 h14 h21 h9 t h0
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h25 : ¬ p false 0 3 := fun t => c582 h h14 t h0 h24 h9 h21
  have h26 : ¬ p false 1 3 := fun t => c608 h h14 h17 h24 h0 t h21
  exact c1436 h _x2 _x7 h8 h18 h25 h26 h23 _x17
theorem c11247 (_x23 : p true 0 2) (_x21 : p false 5 6) (_x37 : p true 3 4) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 _x40
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p false 0 3 := fun t => c4853 h _x34 h1 t _x2 _x1
  have h3 : ¬ p false 1 5 := fun t => c464 h h1 _x2 _x15 _x21 t _x9
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  exact c81 h h4 _x23 _x28 h5 _x40 _x37
theorem c11248 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1151 h _x22 _x23 _x25 h0 _x32 _x36 _x39 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c1150 h _x22 _x23 _x25 h0 _x32 _x36 _x39 t)
  exact c765 h _x29 _x28 _x34 h1 h2 _x38
theorem c11249 (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1155 h _x22 _x23 _x24 h0 _x32 _x36 _x39 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c1156 h _x22 _x23 _x24 h0 _x32 _x36 _x39 t)
  exact c765 h _x29 _x28 _x34 h2 h1 _x38
theorem c11250 (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h0 _x29 t _x17)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11231 h t _x7 _x36 _x17 _x27 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c11246 h t _x39 _x12 _x7 _x36 _x17 _x27 _x29)
  have h6 : ¬ p false 3 4 := fun t => c172 h h5 h2 h1 t h3 h4
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p true 1 6 := fun t => c11244 h t h8 _x7 _x36 _x17 _x27 _x29
  have h10 : ¬ p false 4 5 := fun t => c11242 h t h8 _x7 _x36 _x17 _x27 _x29
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p true 0 1 := fun t => c11216 h _x21 h9 _x7 t _x36 h8 _x17 _x27 _x29
  have h18 : ¬ p true 0 2 := fun t => c11247 h t _x21 h7 h5 h11 h2 h12 h4 h1 h13 h14 _x29
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c11248 h t h18 h17 _x39 h9 h12 _x36 h13 h14 _x29)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c11249 h t h18 h17 _x39 h9 h12 _x36 h13 h14 _x29)
  have h21 : ¬ p true 1 5 := fun t => c117 h h19 h20 h8 h12 t h11
  have h22 : ¬ p true 2 5 := fun t => c109 h h19 h20 _x29 h12 t h11
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : ¬ p false 1 3 := fun t => c342 h h16 h5 h4 h3 t h23
  have h26 : ¬ p false 0 4 := fun t => c464 h t h5 h4 _x21 h23 h1
  have h27 : ¬ p false 4 6 := fun t => c462 h h16 h5 h4 t h1 h23
  have h28 : ¬ p false 0 3 := fun t => c288 h t h2 h23 h24 h4 h3
  exact c1633 h h28 h25 _x12 _x17 h26 h0 h10 h27
theorem c11251 (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 1 6 := fun t => c11244 h t h0 _x7 _x36 _x17 _x27 _x29
  have h2 : ¬ p false 4 5 := fun t => c11242 h t h0 _x7 _x36 _x17 _x27 _x29
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11231 h t _x7 _x36 _x17 _x27 _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h7 _x29 t _x17)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c11246 h t _x39 _x12 _x7 _x36 _x17 _x27 _x29)
  have h15 : ¬ p false 3 4 := fun t => c172 h h14 h4 h8 t h13 h6
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p false 5 6 := fun t => c11250 h t _x39 _x12 _x7 _x36 _x17 _x27 _x29
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 4 6 := fun t => c765 h _x29 h5 h10 t h18 h9
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h21 : ¬ p false 2 5 := fun t => c402 h h12 h4 h8 h20 h6 t
  have h22 : ¬ p false 1 5 := fun t => c462 h h12 h14 h6 h20 h8 t
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c3724 h t _x39 h5 h10 h24 h16 h3 h0 h1 _x29 h19 _x36 h23)
  have h26 : ¬ p true 0 4 := fun t => c43 h t h25 _x29 h9 h23 h10
  have h27 : ¬ p true 0 3 := fun t => c33 h t h25 h5 h23 h3 h16
  exact c11215 h _x39 h24 h26 h27 h3 h1 h25 _x36 h0 h9 h10 _x29
theorem c11252 (_x18 : p false 3 6) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c588 h _x5 _x4 _x9 t _x18 _x21
  exact c11195 h _x10 _x4 h0 _x18 _x21 _x7 _x15 _x9 _x17 _x13 _x6 _x5
theorem c11253 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 1 6 := fun t => c11244 h t h0 _x7 _x36 _x17 _x27 _x29
  have h2 : ¬ p false 4 5 := fun t => c11242 h t h0 _x7 _x36 _x17 _x27 _x29
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c11251 h t _x12 _x7 _x36 _x17 _x27 _x29)
  have h7 : ¬ p true 5 6 := fun t => c761 h _x29 h4 h5 h3 t h6
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c11216 h h8 h1 _x7 t _x36 h0 _x17 _x27 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h12 _x29 t _x17)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h19 : ¬ p true 0 4 := fun t => c73 h t h18 h4 _x29 h14 h3
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : ¬ p false 2 5 := fun t => c472 h h17 h20 h13 h10 h11 t
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h23 : ¬ p true 4 6 := fun t => c773 h _x29 h4 h22 h3 t h6
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h23)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c1144 h h9 t h19 h16 h1 _x36 h23 h7)
  have h26 : ¬ p true 1 5 := fun t => c97 h h25 h18 h5 h3 t _x29
  have h27 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h26)
  have h28 : ¬ p false 3 6 := fun t => c11252 h t h27 h20 h8 _x7 h11 h13 _x17 h12 h15 h17
  have h29 : ¬ p false 3 4 := fun t => c11202 h h27 t h28 h20 h8 _x7 h11 _x17 _x27 _x29
  have h30 : p false 0 3 := Classical.byContradiction (fun t => c7390 h _x2 h18 _x7 h27 h8 h21 t h28 h4 h12 _x29 _x17)
  have h31 : p false 1 3 := Classical.byContradiction (fun t => c1432 h _x2 _x7 h12 h21 t h29 _x17 h28)
  exact c552 h h17 h30 h31 h13 h24 h8
theorem c11254 (_x35 : p true 2 5) (_x37 : p true 3 4) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x9 : p false 1 4) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 _x34 _x40 t _x39
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c773 h _x29 _x28 _x35 _x40 t _x39
  have h5 : ¬ p true 1 5 := fun t => c3645 h t _x40 _x28 _x35 _x37 _x33 _x34 h4 _x32 _x29 h0 _x36
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  exact c462 h h3 _x2 h1 h6 _x9 h7
theorem c11255 (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11253 h t _x12 _x7 _x36 _x17 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 4 5 := fun t => c11242 h t h1 _x7 _x36 _x17 _x27 _x29
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c11251 h t _x12 _x7 _x36 _x17 _x27 _x29)
  have h7 : ¬ p true 5 6 := fun t => c761 h _x29 h4 h5 h3 t h6
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 1 6 := fun t => c11244 h t h1 _x7 _x36 _x17 _x27 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c11231 h t _x7 _x36 _x17 _x27 _x29)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h13 _x29 t _x17)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c516 h h16 h11 h14 t _x18 h8
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c11254 h t h18 h0 h6 h9 h3 h1 h4 _x36 h14 h5 _x29
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c402 h h16 h11 h14 t h12 h20
  have h22 : ¬ p false 1 3 := fun t => c282 h h16 h11 t _x18 h12 h20
  have h23 : ¬ p false 0 4 := fun t => c472 h h16 t h14 h10 h12 h20
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c1633 h t h22 _x12 _x17 h23 h13 h2 h21)
  have h26 : ¬ p true 1 5 := fun t => c751 h t h4 h1 h6 h24 h3
  have h27 : ¬ p false 1 5 := fun t => c288 h h25 h11 t h20 h12 _x18
  exact c10 h h27 h26
theorem c11256 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x9 : p false 1 4) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 _x34 _x40 t _x39
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c773 h _x29 _x28 _x35 _x40 t _x39
  have h5 : ¬ p true 0 4 := fun t => c109 h t _x24 _x29 _x28 _x35 _x40
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c1149 h _x22 t h5 h2 _x32 _x36 h4 h0)
  have h8 : ¬ p false 1 5 := fun t => c462 h h3 _x2 h1 h6 _x9 t
  have h9 : ¬ p true 1 5 := fun t => c97 h _x24 h7 _x34 _x40 t _x29
  exact c10 h h8 h9
theorem c11257 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c11255 h t _x12 _x7 _x36 _x17 _x27 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11253 h t _x12 _x7 _x36 _x17 _x27 _x29)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 1 6 := fun t => c11244 h t h2 _x7 _x36 _x17 _x27 _x29
  have h4 : ¬ p false 4 5 := fun t => c11242 h t h2 _x7 _x36 _x17 _x27 _x29
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c11251 h t _x12 _x7 _x36 _x17 _x27 _x29)
  have h9 : ¬ p true 5 6 := fun t => c761 h _x29 h6 h7 h5 t h8
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 0 1 := fun t => c11216 h h10 h3 _x7 t _x36 h2 _x17 _x27 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c11231 h t _x7 _x36 _x17 _x27 _x29)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h15 _x29 t _x17)
  have h17 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h20 : ¬ p true 2 5 := fun t => c11256 h t h19 h1 h11 h8 h3 h5 h6 _x36 h16 h7 _x29
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 4 6 := fun t => c402 h h18 h13 h16 t h14 h21
  have h23 : ¬ p false 0 4 := fun t => c472 h h18 t h16 h12 h14 h21
  exact c1618 h _x3 _x12 _x17 h0 h23 h15 h4 h22
theorem c11258 (_x12 : ¬ p false 2 3) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11231 h t _x7 _x36 _x17 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p false 4 5 := fun t => c11242 h t h8 _x7 _x36 _x17 _x27 _x29
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c11244 h t h8 _x7 _x36 _x17 _x27 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c11251 h t _x12 _x7 _x36 _x17 _x27 _x29)
  have h14 : ¬ p true 5 6 := fun t => c761 h _x29 h1 h5 h10 t h13
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c11253 h t _x12 _x7 _x36 _x17 _x27 _x29)
  have h17 : ¬ p false 3 6 := fun t => c11255 h t _x12 _x7 _x36 _x17 _x27 _x29
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c11257 h t _x12 _x7 _x36 _x17 _x27 _x29)
  have h19 : ¬ p false 0 4 := fun t => c4881 h t h18 h0 h16
  have h20 : ¬ p false 3 4 := fun t => c220 h h18 h16 h2 h12 h4 t
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h22 : ¬ p true 2 5 := fun t => c11254 h t h21 h16 h13 h11 h10 h8 h1 _x36 h4 h5 _x29
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h24 : ¬ p false 4 6 := fun t => c402 h h7 h0 h4 t h2 h23
  have h25 : ¬ p false 1 3 := fun t => c336 h h18 h16 h23 h15 h12 t
  exact c1613 h h25 _x12 _x17 h17 h19 h3 h9 h24
theorem c11259 (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c11258 h t _x7 _x36 _x17 _x27 _x29)
  have h2 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h0 t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c11231 h t _x7 _x36 _x17 _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 3 4 := fun t => c170 h h7 h6 h5 t h1 h8
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h15 : ¬ p false 4 6 := fun t => c176 h h3 h6 h5 t h14 h1
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c765 h _x29 h10 h11 h16 t h0
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c400 h h3 h6 h5 t h18 h8
  have h20 : ¬ p false 1 3 := fun t => c276 h h13 h6 t h1 h8 h18
  have h21 : ¬ p false 1 5 := fun t => c296 h h3 h6 t h18 h14 h1
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c1262 h _x7 h20 h21 t h4 h9 h19 h15)
  have h24 : ¬ p false 2 5 := fun t => c302 h h13 h6 h23 h14 h1 t
  have h25 : ¬ p false 0 4 := fun t => c208 h t h3 h1 h14 h23 h5
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c14 h h24 t)
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c4 h h25 t)
  have h28 : ¬ p true 1 6 := fun t => c811 h t _x29 h0 h26 h11 h16
  have h29 : ¬ p true 0 3 := fun t => c109 h h27 t _x29 h10 h26 h22
  have h30 : ¬ p true 0 1 := fun t => c43 h h27 t _x29 h0 h26 h11
  exact c11249 h h29 h2 h30 _x39 h28 h10 _x36 h0 h11 _x29
theorem c11260 (_x18 : p false 3 6) (_x11 : p false 1 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x9 : p false 1 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c176 h _x2 _x1 _x9 t _x18 _x12
  have h3 : ¬ p false 2 5 := fun t => c302 h h1 _x1 _x11 _x18 _x12 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  exact c773 h _x29 _x28 h5 _x40 h4 _x39
theorem c11261 (_x35 : p true 2 5) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c759 h t _x28 _x34 _x40 _x38 _x39
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 _x38 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 4 6 := fun t => c773 h _x29 _x28 _x35 _x40 t _x39
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c174 h t _x1 _x9 h5 h3 _x12
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c29 h h7 t _x28 _x34 _x40 _x38
  exact c11256 h _x35 h7 h2 h8 _x39 h0 _x40 _x28 _x36 _x9 _x34 _x29
theorem c11262 (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11259 h t _x7 _x36 _x17 _x27 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c11258 h t _x7 _x36 _x17 _x27 _x29)
  have h3 : ¬ p true 0 2 := fun t => c5792 h h2 _x29 h1 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c11231 h t _x7 _x36 _x17 _x27 _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h8 _x29 t _x17)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c400 h h4 h5 h9 t _x21 h7
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c759 h t h6 h10 h15 h1 h0
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c11260 h t h17 h15 h0 h4 h2 h5 h6 h9 _x29
  have h19 : ¬ p true 2 5 := fun t => c11261 h t h15 h0 h2 h5 h6 _x36 h9 h1 h10 _x29
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c402 h h13 h5 h9 t h7 h20
  have h22 : ¬ p false 0 3 := fun t => c306 h t h5 h17 _x21 h20 h2
  have h23 : ¬ p false 0 4 := fun t => c472 h h13 t h9 h17 h7 h20
  exact c8537 h h18 h23 h8 h21 h14 h20 _x17 h11 h5 _x21 h22
theorem c11263 (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c11231 h t _x7 _x36 _x17 _x27 _x29)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c11258 h t _x7 _x36 _x17 _x27 _x29)
  have h11 : ¬ p true 0 2 := fun t => c5792 h h10 _x29 h3 t
  have h12 : ¬ p false 3 4 := fun t => c170 h h5 h9 h2 t h10 h0
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c11259 h t _x7 _x36 _x17 _x27 _x29)
  have h16 : ¬ p false 5 6 := fun t => c11262 h t _x7 _x36 _x17 _x27 _x29
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c765 h _x29 h8 h4 t h17 h3
  have h19 : ¬ p true 1 5 := fun t => c757 h t h8 h4 h14 h15 h17
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  exact c462 h h7 h13 h0 h20 h2 h21
theorem c11264 (_x23 : p true 0 2) (_x28 : p true 1 2) (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h7 : ¬ p false 4 5 := fun t => c498 h h3 h5 t h2 h6 h0
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h9 _x23
  have h12 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 h9 h8
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c11223 h t _x36 h11 _x17 _x27 _x29)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : ¬ p false 5 6 := fun t => c468 h h5 h14 h2 h6 h0 t
  have h16 : ¬ p false 3 4 := fun t => c150 h h14 h13 h6 h0 _x18 t
  have h17 : ¬ p false 0 3 := fun t => c248 h h14 t _x18 h0 h6 h2
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h21 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h10 t h18 h9
  have h22 : ¬ p true 1 5 := fun t => c81 h h20 _x23 _x28 t h8 h19
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h22)
  exact c488 h h5 h14 h23 h0 h6 h24
theorem c11265 (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h0 _x29 t _x17)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 0 4 := fun t => c468 h h4 t h1 h2 h5 _x21
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c11264 h t _x28 _x18 _x36 _x17 _x27 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c432 h h4 h9 h2 h1 t _x21
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 3 4 := fun t => c194 h h11 h9 h2 h1 t _x18
  have h13 : ¬ p false 4 5 := fun t => c498 h h11 h4 t h1 h2 h5
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c11223 h _x1 _x36 t _x17 _x27 _x29)
  have h19 : ¬ p true 2 5 := fun t => c43 h h7 h17 _x29 h15 t h16
  have h20 : ¬ p true 0 3 := fun t => c29 h t h17 _x28 h16 h14 h15
  have h21 : ¬ p false 1 5 := fun t => c370 h h11 h4 t h2 h18 _x18
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  exact c7509 h h12 h18 h0 h21 h10 h23 h4 _x1 h22 h5 h13 _x21
theorem c11266 (_x21 : p false 5 6) (_x28 : p true 1 2) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 0 2 := fun t => c11264 h t _x28 h0 _x36 _x17 _x27 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h10 : ¬ p false 4 5 := fun t => c498 h h6 h8 t h5 h9 h3
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : ¬ p false 0 4 := fun t => c468 h h8 t h5 h9 h3 _x21
  have h15 : ¬ p false 4 6 := fun t => c432 h h8 h2 h9 h5 t _x21
  have h16 : ¬ p false 1 3 := fun t => c312 h h8 h2 h9 t h0 _x21
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c11265 h t _x21 _x28 h0 _x36 _x17 _x27 _x29)
  have h20 : ¬ p false 2 3 := fun t => c264 h h8 h19 h9 t h0 _x21
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c11222 h _x21 h9 t h3 h20 _x17 _x27 _x29
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c1633 h t h16 h20 _x17 h14 h4 h10 h15)
  have h24 : ¬ p true 1 6 := fun t => c747 h t _x28 h21 h12 h11 h18
  have h25 : ¬ p false 1 5 := fun t => c368 h h8 h23 h0 h3 h9 t
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c11249 h t h1 h22 _x39 h24 _x28 _x36 h12 h13 _x29)
  have h27 : p true 1 5 := Classical.byContradiction (fun t => c10 h h25 t)
  exact c117 h h17 h26 h21 _x28 h27 h11
theorem c11267 (_x28 : p true 1 2) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h8 : ¬ p false 4 5 := fun t => c498 h h4 h6 t h3 h7 h1
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : ¬ p true 0 2 := fun t => c11264 h t _x28 h0 _x36 _x17 _x27 _x29
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c194 h h4 h13 h7 h3 t h0
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p false 5 6 := fun t => c11266 h t _x28 _x39 _x36 _x17 _x27 _x29
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h11 t h17 h10
  have h19 : ¬ p true 1 6 := fun t => c755 h t _x28 h11 h15 h10 h17
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h21 : ¬ p false 2 5 := fun t => c494 h h4 h6 t h7 h3 h20
  have h22 : ¬ p false 0 3 := fun t => c196 h t h13 h7 h3 h20 h0
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h25 : ¬ p true 0 1 := fun t => c29 h h24 t _x28 h11 h9 h10
  have h26 : ¬ p true 0 4 := fun t => c109 h t h24 _x29 _x28 h23 h9
  exact c1151 h h25 h12 h26 h5 h19 _x36 _x39 h18
theorem c11269 (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1401 h _x22 _x28 _x30 _x31 _x27 _x36 _x39 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1400 h _x22 _x28 _x30 _x31 _x27 _x36 _x39 t)
  exact c629 h _x25 _x23 _x33 _x38 h1 h0
theorem c11270 (_x23 : p true 0 2) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h0 _x29 t _x17)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 0 4 := fun t => c468 h h4 t h1 h2 h5 _x21
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c11267 h t _x39 _x36 _x17 _x27 _x29
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 4 5 := fun t => c498 h h10 h4 t h1 h2 h5
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h15 : ¬ p false 2 3 := fun t => c5792 h t _x29 h13 _x23
  have h16 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 h13 h12 h14
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c11223 h t _x36 h15 _x17 _x27 _x29)
  have h19 : ¬ p true 1 5 := fun t => c85 h h7 _x23 h17 _x29 t h12
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : ¬ p false 0 3 := fun t => c368 h h4 t h9 h5 h2 h20
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c11269 h t h19 h17 h16 _x23 h7 h8 _x39 _x36 h13 _x27)
  have h23 : ¬ p true 2 5 := fun t => c10511 h _x23 h7 _x21 h12 h5 h18 h22 h2 t _x29
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h25 : ¬ p false 4 6 := fun t => c494 h h10 h4 h24 h2 h1 t
  have h26 : ¬ p false 1 3 := fun t => c374 h h10 h4 h24 h2 t h9
  exact c1633 h h21 h26 h15 _x17 h6 h0 h11 h25
theorem c11271 (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h5 : ¬ p true 0 2 := fun t => c11270 h t _x21 _x39 _x36 _x17 _x27 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c432 h h1 h6 h4 h3 t _x21
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p false 1 3 := fun t => c312 h h1 h6 h4 t h9 _x21
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : ¬ p false 0 4 := fun t => c468 h h1 t h3 h4 h11 _x21
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p false 4 5 := fun t => c498 h h13 h1 t h3 h4 h11
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c11223 h t _x36 _x12 _x17 _x27 _x29)
  have h20 : ¬ p true 0 1 := fun t => c11222 h _x21 h4 t h11 _x12 _x17 _x27 _x29
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c1633 h t h10 _x12 _x17 h12 h2 h14 h7)
  have h22 : ¬ p false 2 5 := fun t => c268 h h21 h19 h4 t _x21 h9
  have h23 : ¬ p false 1 5 := fun t => c368 h h1 h21 h9 h11 h4 t
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h26 : ¬ p true 1 6 := fun t => c811 h t _x29 h16 h24 h17 h8
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c3624 h h0 h5 h20 _x39 h25 h15 h17 h26 _x29 t _x36 h24)
  exact c793 h h25 _x29 h18 h17 h8 h27
theorem c11272 (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c11267 h t _x39 _x36 _x17 _x27 _x29
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h9 : ¬ p false 4 5 := fun t => c498 h h5 h7 t h4 h8 h2
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : ¬ p false 0 4 := fun t => c468 h h7 t h4 h8 h2 _x21
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 0 2 := fun t => c11270 h t _x21 _x39 _x36 _x17 _x27 _x29
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c432 h h7 h16 h8 h4 t _x21
  have h18 : ¬ p false 1 3 := fun t => c312 h h7 h16 h8 t h1 _x21
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c11271 h t _x21 _x39 _x36 _x17 _x27 _x29)
  have h21 : ¬ p false 0 1 := fun t => c264 h h7 t h8 h20 h1 _x21
  have h22 : ¬ p false 1 5 := fun t => c370 h h5 h7 t h8 h20 h1
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1 h h21 t)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  have h25 : ¬ p false 0 3 := fun t => c7507 h h18 h21 h13 h17 h20 t h22 h7 h9 _x21 h3
  have h26 : ¬ p true 2 5 := fun t => c43 h h14 h23 _x29 h11 t h12
  have h27 : ¬ p true 5 6 := fun t => c509 h h14 h23 _x29 h11 t h19
  have h28 : ¬ p true 2 3 := fun t => c63 h h14 h23 h24 h11 t h12
  have h29 : p true 0 3 := Classical.byContradiction (fun t => c3 h h25 t)
  have h30 : p true 1 6 := Classical.byContradiction (fun t => c1605 h h15 h0 h28 h26 _x27 t _x39 h27)
  exact c545 h h29 h23 h30 h19 h10 h11
theorem c11273 (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h0 _x40 t _x29
  have h2 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 _x35 _x40 t _x29
  exact c1401 h _x22 _x28 h2 h1 _x27 _x36 _x39 _x41
theorem c11274 (_x25 : p true 0 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 _x40 h2
  have h4 : ¬ p true 1 5 := fun t => c85 h _x25 _x23 h1 _x29 t _x40
  have h5 : ¬ p true 1 4 := fun t => c103 h _x25 _x23 _x35 _x38 _x29 t
  exact c11269 h h5 h4 h1 h3 _x23 _x25 _x28 _x39 _x36 _x38 _x27
theorem c11275 (_x35 : p true 2 5) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h7 : ¬ p false 4 5 := fun t => c498 h h3 h5 t h2 h6 h0
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 h9 h8 h10
  have h12 : ¬ p false 5 6 := fun t => c11272 h t _x39 _x36 _x17 _x27 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c11267 h t _x39 _x36 _x17 _x27 _x29
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h16 : ¬ p true 0 4 := fun t => c11274 h t _x35 _x23 h14 _x39 h8 _x36 h9 _x27 _x29
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c248 h h17 t h15 h0 h6 h2
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c645 h h19 _x23 h10 t h13 h9
  exact c11273 h h19 h20 _x35 h11 _x23 h14 _x39 h8 _x36 _x27 _x29
theorem c11276 (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c11272 h t _x39 _x36 _x17 _x27 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h10 : ¬ p false 4 5 := fun t => c498 h h6 h8 t h5 h9 h3
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : ¬ p false 2 3 := fun t => c5792 h t _x29 h12 _x23
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c791 h t _x29 h15 h13 h11 h1
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p true 2 5 := fun t => c11275 h t _x23 _x39 _x36 _x17 _x27 _x29
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c494 h h6 h8 h19 h9 h5 t
  have h21 : ¬ p false 1 3 := fun t => c374 h h6 h8 h19 h9 t h2
  have h22 : ¬ p false 0 3 := fun t => c366 h h8 t h2 h17 h9 h19
  have h23 : ¬ p false 0 4 := fun t => c472 h h8 t h5 h17 h3 h19
  exact c1633 h h22 h21 h14 _x17 h23 h4 h10 h20
theorem c11277 (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x36 : ¬ p true 2 6) (_x9 : p false 1 4) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 0 3 := fun t => c196 h t h0 _x7 _x9 h5 h1
  have h7 : ¬ p false 1 5 := fun t => c462 h h4 h0 h2 h5 _x9 t
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : ¬ p true 0 1 := fun t => c67 h h8 t h9 _x40 _x34 _x33
  have h11 : ¬ p true 0 4 := fun t => c113 h t h8 _x29 h9 _x35 _x34
  exact c1151 h h10 _x23 h11 h3 _x32 _x36 _x39 _x41
theorem c11278 (_x33 : p true 2 3) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x39 : ¬ p true 3 6) (_x7 : p false 1 2) (_x36 : ¬ p true 2 6) (_x9 : p false 1 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 3 4 := fun t => c194 h h2 h3 _x7 _x9 t h1
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c803 h t _x29 h5 h0 _x35 _x42
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c498 h h2 h9 t _x9 _x7 h7
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c11277 h t _x33 h6 _x35 _x23 _x39 h11 _x7 _x36 _x9 h0 _x29)
  have h13 : ¬ p true 1 5 := fun t => c793 h t _x29 _x33 h0 h12 _x42
  have h14 : ¬ p true 1 4 := fun t => c797 h t _x29 _x33 _x35 _x42 h12
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c893 h _x23 t h8 _x27 _x28 h14 h13 h6)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c898 h _x23 t h8 _x27 _x28 h14 h13 h6)
  exact c677 h h15 h16 _x33 _x35 _x42 h12
theorem c11279 (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h0 _x29 t _x17)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 2 := fun t => c11276 h t _x39 _x36 _x17 _x27 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c194 h h4 h6 h2 h1 t h3
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p false 5 6 := fun t => c11272 h t _x39 _x36 _x17 _x27 _x29
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 1 2 := fun t => c11267 h t _x39 _x36 _x17 _x27 _x29
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p true 1 6 := fun t => c803 h t _x29 h8 h14 _x35 h10
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p true 2 3 := fun t => c11278 h t _x35 h5 h10 h11 _x39 h2 _x36 h1 _x27 _x29
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c370 h h4 h16 t h2 h20 h3
  have h22 : ¬ p false 0 4 := fun t => c250 h h4 t h1 h2 h20 h3
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h25 : ¬ p true 0 3 := fun t => c113 h h24 t _x29 h23 _x35 h14
  have h26 : ¬ p true 0 1 := fun t => c43 h h24 t _x29 h13 _x35 h14
  have h27 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h25)
  have h28 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h26)
  have h29 : ¬ p false 4 6 := fun t => c174 h h27 h28 h1 t h12 h20
  have h30 : p false 2 5 := Classical.byContradiction (fun t => c8124 h t h29 h0 h27 h22 h20 _x17 h7 h6 h4 h2 h18 h3)
  exact c366 h h16 h27 h3 h18 h2 h30
theorem c11280 (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c494 h h0 h2 _x14 _x7 _x9 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 1 3 := fun t => c374 h h0 h2 _x14 _x7 t _x18
  have h6 : ¬ p false 4 5 := fun t => c498 h h0 h2 t _x9 _x7 _x15
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : ¬ p true 1 6 := fun t => c791 h t _x29 h10 h9 h7 _x42
  have h12 : ¬ p true 1 5 := fun t => c793 h t _x29 h10 h9 h4 _x42
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : ¬ p false 0 3 := fun t => c366 h h2 t _x18 h13 _x7 _x14
  have h16 : ¬ p false 0 4 := fun t => c472 h h2 t _x9 h13 _x15 _x14
  exact c2158 h h5 _x12 h8 _x7 h3 h6 h14 h15 h16 h0 _x2
theorem c11281 (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p true 1 2 := fun t => c11267 h t _x39 _x36 _x17 _x27 _x29
  have h11 : ¬ p false 5 6 := fun t => c11272 h t _x39 _x36 _x17 _x27 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c11276 h t _x39 _x36 _x17 _x27 _x29
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p true 2 5 := fun t => c11279 h t _x39 _x36 _x17 _x27 _x29
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c494 h h6 h8 h16 h0 h3 t
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c11280 h t h16 h14 h12 h9 h0 h1 h3 _x27 _x29)
  have h20 : ¬ p false 1 5 := fun t => c370 h h6 h8 t h0 h19 h9
  have h21 : ¬ p false 0 4 := fun t => c250 h h6 t h3 h0 h19 h9
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h24 : ¬ p true 2 3 := fun t => c793 h h22 _x29 t h5 h18 h12
  have h25 : ¬ p true 0 3 := fun t => c557 h h23 t _x29 h22 h12 h18
  have h26 : ¬ p true 0 1 := fun t => c509 h h23 t _x29 h4 h12 h18
  exact c949 h h26 h25 h7 _x27 h10 h24 h15 _x36
theorem c11282 (_x28 : p true 1 2) (_x23 : p true 0 2) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 _x34 _x40 t _x39
  have h3 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 _x40
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  exact c468 h h1 h5 _x9 _x7 _x15 h4
theorem c11283 (_x25 : p true 0 4) (_x35 : p true 2 5) (_x28 : ¬ p true 1 2) (_x23 : p true 0 2) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 1 5 := fun t => c85 h _x25 _x23 h1 _x29 t _x40
  have h4 : ¬ p true 1 4 := fun t => c103 h _x25 _x23 _x35 _x38 _x29 t
  have h5 : ¬ p true 5 6 := fun t => c633 h _x25 _x23 h1 _x39 t _x40
  have h6 : ¬ p true 4 6 := fun t => c649 h _x25 _x23 _x35 _x38 _x39 t
  exact c2663 h h3 h4 _x36 h6 _x28 _x27 h5 _x35 _x38 _x25 h2
theorem c11284 (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c498 h h6 h8 t h3 h5 h4
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c11281 h t _x36 _x17 _x27 _x29)
  have h12 : ¬ p true 1 2 := fun t => c11282 h t _x23 h11 h10 h5 h4 h3 h1 h0 _x29
  have h13 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c11283 h t _x35 h12 _x23 h11 h10 _x36 h1 _x27 _x29
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c468 h h8 h16 h3 h5 h4 t
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c641 h t _x23 h0 h10 h18 h11
  have h20 : ¬ p true 1 4 := fun t => c825 h t _x29 h11 h18 _x35 h0
  have h21 : ¬ p true 1 6 := fun t => c791 h t _x29 h14 h0 h10 h18
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c888 h h19 h15 h7 _x27 h12 h20 t h21)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h25 : ¬ p false 3 4 := fun t => c242 h h6 h22 t h3 h5 h4
  have h26 : ¬ p false 3 6 := fun t => c248 h h16 h22 t h4 h5 h3
  have h27 : ¬ p true 4 6 := fun t => c823 h h23 _x29 h11 t h0 _x35
  have h28 : ¬ p false 2 5 := fun t => c472 h h8 h16 h3 h24 h4 t
  have h29 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h27)
  have h30 : ¬ p false 1 5 := fun t => c488 h h8 h16 h29 h4 h5 t
  have h31 : ¬ p false 1 3 := fun t => c228 h h16 h22 t h5 h4 h29
  exact c1662 h h31 h13 h25 h26 h30 h28 h9 h17
theorem c11285 (_x4 : ¬ p false 0 4) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h0 _x29 t _x17)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h6 : ¬ p true 2 5 := fun t => c11284 h t _x23 _x36 _x17 _x27 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c494 h h2 h4 h7 h5 h1 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h10 _x23
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c11223 h t _x36 h11 _x17 _x27 _x29)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : ¬ p false 4 5 := fun t => c498 h h2 h4 t h1 h5 h14
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h18 : ¬ p true 1 5 := fun t => c85 h h17 _x23 h13 _x29 t h16
  have h19 : ¬ p true 1 6 := fun t => c205 h h17 _x23 h13 _x29 t h9
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : ¬ p false 0 3 := fun t => c2254 h t h0 h8 _x4 h15 h20 h4 h21 h12 h5 h7 h2 h14
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c1618 h h22 h11 _x17 t _x4 h0 h15 h8)
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c1633 h h22 t h11 _x17 _x4 h0 h15 h8)
  exact c374 h h2 h4 h7 h5 h24 h23
theorem c11286 (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h7 : ¬ p false 4 5 := fun t => c498 h h3 h5 t h2 h6 h0
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h9 _x23
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c11284 h t _x23 _x36 _x17 _x27 _x29
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c11285 h t _x23 _x36 _x17 _x27 _x29)
  have h16 : ¬ p false 5 6 := fun t => c468 h h5 h15 h2 h6 h0 t
  have h17 : ¬ p false 1 6 := fun t => c472 h h5 h15 h2 t h0 h14
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  exact c791 h h19 _x29 h12 h10 h8 h18
theorem c11287 (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c368 h _x5 t _x18 _x15 _x7 _x10
  have h1 : ¬ p false 1 3 := fun t => c312 h _x5 _x2 _x7 t _x18 _x21
  exact c2158 h h1 _x12 _x13 _x7 _x20 _x19 _x10 h0 _x4 _x6 _x2
theorem c11288 (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c11287 h t _x12 _x10 _x20 _x4 _x21 _x2 _x19 _x7 _x15 _x13 _x6 _x5
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c1618 h t _x12 _x17 h0 _x4 _x13 _x19 _x20)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c1613 h t _x12 _x17 h0 _x4 _x13 _x19 _x20)
  exact c348 h _x5 h1 h2 _x7 _x15 _x21
theorem c11289 (_x35 : p true 2 5) (_x21 : p false 5 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 0 2 := fun t => c11286 h t _x36 _x17 _x27 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h7 : ¬ p false 4 6 := fun t => c432 h h1 h3 h6 h5 t _x21
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p false 0 4 := fun t => c468 h h1 t h5 h6 h9 _x21
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c11281 h t _x36 _x17 _x27 _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p false 4 5 := fun t => c498 h h13 h1 t h5 h6 h9
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h17 : ¬ p true 0 1 := fun t => c43 h h11 t _x29 h15 _x35 h16
  have h18 : ¬ p true 1 5 := fun t => c823 h t _x29 h12 h8 h16 _x35
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c11288 h t h20 h7 h10 _x21 h3 h14 h6 h9 _x17 h4 h13 h1)
  have h22 : ¬ p false 3 6 := fun t => c264 h h1 h19 h6 h21 t _x21
  have h23 : ¬ p false 1 3 := fun t => c276 h h1 h19 t h21 h9 _x21
  have h24 : ¬ p false 0 3 := fun t => c354 h h13 t h21 h6 h20 _x21
  exact c1623 h h24 h23 _x17 h22 h10 h4 h14 h7
theorem c11290 (_x18 : p false 3 6) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c312 h _x5 _x2 _x7 t _x18 _x21
  have h1 : ¬ p false 0 3 := fun t => c366 h _x5 t _x18 _x11 _x7 _x14
  exact c1633 h h1 h0 _x12 _x17 _x4 _x13 _x19 _x20
theorem c11291 (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 1 5 := fun t => c11288 h _x12 t _x20 _x4 _x21 _x2 _x19 _x7 _x15 _x17 _x13 _x6 _x5
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c859 h t h3 h0 _x34 h1 _x39
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c11290 h t h5 _x12 _x14 _x20 _x4 _x21 _x2 _x19 _x7 _x17 _x13 _x5
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c1618 h t _x12 _x17 h6 _x4 _x13 _x19 _x20)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c1613 h t _x12 _x17 h6 _x4 _x13 _x19 _x20)
  exact c348 h _x5 h7 h8 _x7 _x15 _x21
theorem c11292 (_x18 : p false 3 6) (_x12 : p false 2 3) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x38 : p true 3 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c264 h _x5 t _x7 _x12 _x18 _x21
  have h1 : ¬ p false 1 5 := fun t => c370 h _x6 _x5 t _x7 _x12 _x18
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  exact c529 h _x25 h2 h3 _x38 _x39 _x41
theorem c11293 (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c354 h _x6 t _x12 _x7 _x10 _x21
  have h1 : ¬ p false 1 3 := fun t => c372 h _x6 _x5 _x10 t _x12 _x15
  exact c1623 h h0 h1 _x17 _x18 _x4 _x13 _x19 _x20
theorem c11294 (_x21 : p false 5 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c11286 h t _x36 _x17 _x27 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c11281 h t _x36 _x17 _x27 _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h10 : ¬ p false 4 5 := fun t => c498 h h6 h8 t h5 h9 h3
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : ¬ p false 0 4 := fun t => c468 h h8 t h5 h9 h3 _x21
  have h15 : ¬ p false 4 6 := fun t => c432 h h8 h1 h9 h5 t _x21
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : ¬ p true 2 5 := fun t => c11289 h t _x21 _x36 _x17 _x27 _x29
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c11291 h t h19 h15 h14 _x21 h1 h2 h10 h9 h3 _x17 h4 h13 h6 h8)
  have h21 : ¬ p false 3 6 := fun t => c11292 h t h20 h17 h16 _x21 h2 h9 h12 h6 h8
  have h22 : ¬ p false 1 5 := fun t => c11293 h t h21 h20 h15 h14 _x21 h10 h9 h3 _x17 h4 h6 h8
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  have h24 : ¬ p true 1 2 := fun t => c763 h h23 t h13 h17 h2 h12
  have h25 : ¬ p true 0 1 := fun t => c529 h h16 t h23 h12 h2 h17
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h25)
  have h27 : ¬ p false 3 4 := fun t => c170 h h6 h26 h5 t h20 h3
  have h28 : p false 0 3 := Classical.byContradiction (fun t => c8537 h h21 h14 h4 h15 h10 h19 _x17 h6 h26 _x21 t)
  have h29 : p true 3 4 := Classical.byContradiction (fun t => c16 h h27 t)
  have h30 : ¬ p false 1 6 := fun t => c306 h h28 h26 t _x21 h19 h20
  have h31 : p true 1 6 := Classical.byContradiction (fun t => c11 h h30 t)
  have h32 : ¬ p true 0 3 := fun t => c573 h h16 t h12 h23 h31 h17
  exact c7340 h h31 h29 h11 h32 h18 _x27 h16 h23 h2 _x36 h24 h13 h12
theorem c11295 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x21 : ¬ p false 5 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 4 5 := fun t => c498 h h1 h3 t _x9 _x7 _x15
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p true 1 6 := fun t => c791 h t _x29 h7 h6 h5 h0
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p true 1 4 := fun t => c825 h t _x29 _x39 h0 _x35 h6
  have h11 : ¬ p true 1 2 := fun t => c761 h _x29 t h6 h5 h0 _x39
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h13 : ¬ p false 0 3 := fun t => c4853 h h6 _x4 t h12 _x1
  have h14 : ¬ p false 2 5 := fun t => c472 h h3 _x4 _x9 h9 _x15 t
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 0 4 := fun t => c705 h t h15 _x39 h0 _x35 h6
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c893 h _x23 h16 h2 _x27 h11 h10 t h8)
  have h18 : ¬ p true 4 6 := fun t => c823 h h17 _x29 _x39 t h6 _x35
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c462 h h3 h12 _x15 h19 _x9 t
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c2185 h t _x12 h13 h4 _x21 h9 h14 _x7 h20 _x4 h12)
  have h22 : ¬ p false 3 4 := fun t => c160 h h12 _x1 h21 t h19 _x15
  have h23 : ¬ p false 3 6 := fun t => c192 h _x4 h12 _x7 h21 t h19
  exact c10192 h _x15 h23 _x9 _x4 _x21 h13 _x12 h14 h22 _x1 _x7 h1 h12 h19
theorem c11296 (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c11281 h t _x36 _x17 _x27 _x29)
  have h2 : ¬ p false 5 6 := fun t => c11294 h t _x36 _x17 _x27 _x29
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c825 h t _x29 h1 h3 _x35 h0
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h6 _x29 t _x17)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h12 : ¬ p false 4 5 := fun t => c498 h h8 h10 t h7 h11 h5
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c761 h _x29 t h0 h13 h3 h1
  have h15 : ¬ p true 0 2 := fun t => c11286 h t _x36 _x17 _x27 _x29
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c11223 h t _x36 _x12 _x17 _x27 _x29)
  have h19 : ¬ p true 1 6 := fun t => c791 h t _x29 h17 h0 h13 h3
  have h20 : ¬ p false 0 4 := fun t => c11295 h t h18 _x12 _x35 h2 h15 h1 h11 h5 h7 _x27 _x29
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h22 : ¬ p true 0 3 := fun t => c705 h h21 t h1 h3 _x35 h0
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c3026 h h15 _x27 h4 h14 h19 t h22 h3 h0 h1 h17)
  have h25 : ¬ p false 3 4 := fun t => c242 h h8 h23 t h7 h11 h5
  have h26 : ¬ p true 4 6 := fun t => c823 h h24 _x29 h1 t h0 _x35
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h26)
  have h28 : ¬ p false 2 5 := fun t => c494 h h8 h10 t h11 h7 h27
  have h29 : ¬ p false 3 6 := fun t => c196 h h23 h16 h11 h7 h27 t
  have h30 : ¬ p false 1 5 := fun t => c462 h h10 h16 h5 h27 h7 t
  have h31 : ¬ p false 1 3 := fun t => c224 h h23 h16 h5 h27 h7 t
  exact c1662 h h31 _x12 h25 h29 h30 h28 h12 h2
theorem c11297 (_x10 : p false 1 5) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c462 h _x5 _x2 _x15 t _x9 _x10
  have h1 : ¬ p false 3 4 := fun t => c86 h _x5 _x2 _x12 t _x9 _x10
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c2332 h h3 _x38 _x42 h2 _x40 _x39
theorem c11298 (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 3 4 := fun t => c61 h _x24 _x22 _x31 _x35 _x34 t
  have h1 : ¬ p true 2 3 := fun t => c67 h _x24 _x22 _x31 _x40 _x34 t
  exact c1505 h _x23 _x28 h1 _x36 _x25 _x30 h0 _x41
theorem c11299 (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h7 : ¬ p false 4 5 := fun t => c498 h h3 h5 t h2 h6 h0
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11281 h t _x36 _x17 _x27 _x29)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : ¬ p false 5 6 := fun t => c11294 h t _x36 _x17 _x27 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c761 h _x29 t h10 h8 h12 h9
  have h14 : ¬ p true 0 2 := fun t => c11286 h t _x36 _x17 _x27 _x29
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h17 : ¬ p true 1 4 := fun t => c825 h t _x29 h9 h12 _x35 h10
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c11296 h t _x35 _x36 _x17 _x27 _x29)
  have h19 : ¬ p false 1 5 := fun t => c11297 h t h18 h12 h15 h9 h8 h0 h2 h16 h5
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c823 h h20 _x29 h9 t h10 _x35
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h23 : ¬ p false 2 5 := fun t => c494 h h3 h5 t h6 h2 h22
  have h24 : ¬ p false 0 3 := fun t => c234 h h3 t h18 h6 h2 h22
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h24 t)
  have h26 : ¬ p true 0 4 := fun t => c705 h t h25 h9 h12 _x35 h10
  have h27 : ¬ p true 0 1 := fun t => c11298 h t h26 h25 h21 h20 h17 _x35 h13 h14 h8 _x36 h10
  have h28 : ¬ p false 1 3 := fun t => c202 h h3 h15 h18 t h2 h22
  have h29 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h26)
  have h30 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h27)
  have h31 : ¬ p false 3 6 := fun t => c250 h h3 h29 h2 h6 h18 t
  have h32 : ¬ p false 3 4 := fun t => c170 h h3 h30 h2 t h18 h0
  exact c1672 h h24 h28 h32 h31 h19 h23 h7 h11
theorem c11300 (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h0 _x29 t _x17)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h3 : ¬ p true 0 2 := fun t => c11286 h t _x36 _x17 _x27 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c11281 h t _x36 _x17 _x27 _x29)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c498 h h5 h9 t h1 h2 h7
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p false 5 6 := fun t => c11294 h t _x36 _x17 _x27 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c11299 h t _x36 _x17 _x27 _x29
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c494 h h5 h9 h16 h2 h1 t
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 3 4 := fun t => c2332 h t h12 h14 h18 h11 h6
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c194 h h5 h4 h2 h1 h20 t
  have h22 : ¬ p false 0 3 := fun t => c242 h h5 t h20 h1 h2 h7
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c1618 h h22 _x12 _x17 h21 t h0 h10 h17)
  have h26 : ¬ p true 1 6 := fun t => c791 h t _x29 h24 h23 h11 h14
  have h27 : ¬ p false 1 6 := fun t => c472 h h9 h25 h1 t h7 h16
  exact c11 h h27 h26
theorem c11301 (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h0 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c11263 h t _x36 _x17 _x27 _x29)
  have h8 : ¬ p false 4 5 := fun t => c498 h h3 h5 t h1 h7 h6
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c11281 h t _x36 _x17 _x27 _x29)
  have h11 : ¬ p true 0 2 := fun t => c11286 h t _x36 _x17 _x27 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c11294 h t _x36 _x17 _x27 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c11299 h t _x36 _x17 _x27 _x29
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c494 h h3 h5 h16 h7 h1 t
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 3 4 := fun t => c2332 h t h2 h14 h18 h9 h10
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c11300 h t _x36 _x17 _x27 _x29)
  have h22 : ¬ p false 1 5 := fun t => c11297 h t h21 h14 h12 h10 h9 h6 h1 h2 h5
  have h23 : ¬ p false 0 1 := fun t => c50 h h5 t h1 h20 h21 h16
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1 h h23 t)
  exact c10556 h h20 h18 h12 h9 h24 h6 h25 h1 h7 h3
theorem c11302 (_x25 : ¬ p true 0 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p false 0 1 := fun t => c11237 h _x21 _x19 t _x7 _x15 _x17 _x27 _x29
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c45 h h0 h4 _x29 h1 t h2
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h7 _x29 t _x17)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p false 1 3 := fun t => c618 h h6 h10 _x19 h8 t h11
  have h13 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h0
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h16 : ¬ p false 1 5 := fun t => c11252 h h11 t h15 _x21 _x7 _x15 h8 _x17 h7 h6 h10
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c65 h h0 h4 h17 h1 t h2
  have h19 : ¬ p true 0 3 := fun t => c10945 h h0 h5 t _x39 _x25 h17 h1 h4 h14 _x27 _x29
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h22 : ¬ p false 2 5 := fun t => c720 h h10 h15 h20 h11 _x15 t
  have h23 : ¬ p false 1 6 := fun t => c578 h h10 h21 h11 t h8 _x19
  exact c1176 h h3 h12 h16 h23 _x2 h13 h7 h22
theorem c11303 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h2
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h6 _x29 t _x17)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c11237 h _x21 _x19 t _x7 _x15 _x17 _x27 _x29
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c45 h h2 h12 _x29 h1 t h8
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c11302 h t _x19 _x21 _x39 _x2 _x7 _x15 _x17 _x27 _x29)
  have h15 : ¬ p true 4 6 := fun t => c157 h h14 h12 _x29 h4 h5 t
  have h16 : ¬ p true 2 5 := fun t => c43 h h14 h12 _x29 h1 t h8
  have h17 : ¬ p true 1 5 := fun t => c63 h h14 h12 t h1 h4 h8
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c1904 h h9 h17 h16 h13 _x27 t _x39 h15)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h21 : ¬ p true 0 3 := fun t => c233 h h14 t _x29 h19 h5 h8
  have h22 : ¬ p false 0 3 := fun t => c582 h h10 t h0 h18 h7 h20
  exact c3 h h22 h21
theorem c11304 (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c11303 h t _x21 _x39 _x2 _x7 _x15 _x17 _x27 _x29
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c785 h _x29 h2 h3 t h11 h6
  have h13 : ¬ p true 1 6 := fun t => c815 h t _x29 h6 h11 h7 h3
  have h14 : ¬ p true 0 1 := fun t => c45 h h1 t _x29 h6 h11 h7
  have h15 : ¬ p true 0 4 := fun t => c73 h t h1 h2 _x29 h6 h11
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h19 : ¬ p false 2 5 := fun t => c402 h h9 h17 h5 h16 _x15 t
  have h20 : ¬ p false 3 4 := fun t => c516 h h9 h17 h5 t h0 _x21
  have h21 : ¬ p false 1 3 := fun t => c588 h h9 h18 h5 t h0 _x21
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c1436 h _x2 _x7 h4 h19 t h21 h20 _x17)
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h25 : ¬ p true 0 3 := fun t => c10300 h t h11 h23 h1 h24 h5 _x21 h0 h2 h22 _x29
  have h26 : ¬ p true 5 6 := fun t => c789 h _x29 h2 h3 t h11 h24
  exact c1143 h h14 h25 h15 h8 h13 _x39 h12 h26
theorem c11305 (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 h1
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h6 _x29 t _x17)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p false 5 6 := fun t => c11304 h t _x39 _x2 _x7 _x15 _x17 _x27 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c281 h h1 t _x29 h0 h14 h5
  have h16 : ¬ p true 4 6 := fun t => c765 h _x29 h4 h8 t h14 h0
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h19 : ¬ p false 2 5 := fun t => c402 h h11 h17 h7 h18 _x15 t
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c11238 h t h14 h20 h3 h17 h4 _x15 _x17 _x27 _x29
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 4 5 := fun t => c11239 h h12 _x2 h22 h19 t h17 _x7 h7 _x17 h6 h9 h11
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c1532 h _x2 _x7 h2 h6 t _x17 h23 h13)
  have h26 : ¬ p true 3 4 := fun t => c789 h _x29 h4 h5 h14 h24 t
  have h27 : ¬ p false 3 4 := fun t => c612 h h9 h11 h25 h7 t h12
  exact c16 h h27 h26
theorem c11306 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11305 h t _x2 _x7 _x15 _x17 _x27 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c11237 h _x21 _x19 t _x7 _x15 _x17 _x27 _x29
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c163 h t h11 _x29 h0 h2 h6
  have h13 : ¬ p true 1 5 := fun t => c293 h h1 h11 t h5 h0 h2
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h16 : ¬ p false 3 6 := fun t => c11252 h t h15 h14 _x21 _x7 _x15 h4 _x17 h3 h7 h9
  have h17 : ¬ p false 2 5 := fun t => c8388 h _x15 _x17 t _x19 h14 h15 _x29
  exact c11234 h h15 h16 _x2 _x21 h17 _x19 _x7 _x17 _x27 _x29
theorem c11307 (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11305 h t _x2 _x7 _x15 _x17 _x27 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c11306 h t _x21 _x2 _x7 _x15 _x17 _x27 _x29
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c785 h _x29 h2 h3 t h12 h6
  have h14 : ¬ p true 1 5 := fun t => c819 h t _x29 h0 h3 h7 h12
  have h15 : ¬ p true 0 1 := fun t => c45 h h1 t _x29 h6 h12 h7
  have h16 : ¬ p true 0 4 := fun t => c73 h t h1 h2 _x29 h6 h12
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h21 : ¬ p false 2 5 := fun t => c402 h h10 h19 h5 h17 _x15 t
  have h22 : ¬ p false 3 6 := fun t => c11252 h t h18 h20 _x21 _x7 _x15 h5 _x17 h4 h8 h10
  have h23 : ¬ p false 3 4 := fun t => c11202 h h18 t h22 h20 _x21 _x7 _x15 _x17 _x27 _x29
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c7390 h _x2 h1 _x7 h18 _x21 h21 t h22 h2 h4 _x29 _x17)
  have h25 : p false 1 3 := Classical.byContradiction (fun t => c1432 h _x2 _x7 h4 h21 t h23 _x17 h22)
  exact c552 h h10 h24 h25 h5 h17 _x21
theorem c11308 (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 h9
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c11305 h t _x2 _x7 _x15 _x17 _x27 _x29)
  have h13 : ¬ p false 5 6 := fun t => c11307 h t _x2 _x7 _x15 _x17 _x27 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c281 h h9 t _x29 h4 h14 h1
  have h16 : ¬ p true 4 5 := fun t => c761 h _x29 h0 h5 t h14 h12
  have h17 : ¬ p true 1 4 := fun t => c817 h t _x29 h4 h14 h1 h5
  have h18 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h5 t h14 h4
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h21 : ¬ p true 1 5 := fun t => c11240 h t h17 h16 h12 h9 h15 h18 h14 h0 h5 _x27 h7
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h23 : ¬ p false 2 5 := fun t => c398 h h6 h19 h3 h20 t _x15
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h26 : ¬ p true 1 6 := fun t => c11238 h t h14 h25 h11 h19 h0 _x15 _x17 _x27 _x29
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h26)
  have h28 : ¬ p false 3 6 := fun t => c11239 h t _x2 h27 h23 h20 h19 _x7 h3 _x17 h2 h6 h8
  have h29 : ¬ p false 3 4 := fun t => c11241 h t h24 h28 _x2 h27 h23 h20 _x7 _x17 h2 h6 h8
  have h30 : p false 0 3 := Classical.byContradiction (fun t => c5964 h h2 t _x2 h3 h28 _x7 h19 h8 h22 h29 _x17)
  have h31 : p false 1 3 := Classical.byContradiction (fun t => c1432 h _x2 _x7 h2 h23 t h29 _x17 h28)
  exact c558 h h8 h30 h31 h27 h22 h20
theorem c11309 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11308 h t _x7 _x15 _x17 _x27 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c11237 h _x21 _x19 t _x7 _x15 _x17 _x27 _x29
  have h9 : ¬ p false 1 6 := fun t => c458 h h7 h0 _x15 t h3 _x19
  have h10 : ¬ p false 3 4 := fun t => c658 h h7 h0 _x15 _x18 t _x19
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h12 : ¬ p false 2 3 := fun t => c11226 h _x19 t h8 _x7 _x15 _x17 _x27 _x29
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : ¬ p true 0 3 := fun t => c181 h t h11 h13 h1 h5 h14
  have h17 : ¬ p true 0 4 := fun t => c179 h t h11 h13 h1 h15 h14
  have h18 : ¬ p true 1 5 := fun t => c857 h h13 t h4 h14 h5 h1
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  exact c584 h h20 h19 _x18 _x21 h21 h3
theorem c11310 (_x23 : p true 0 2) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 _x40 _x34
  have h1 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 _x40
  have h2 : ¬ p true 0 3 := fun t => c97 h t _x23 _x34 _x40 _x31 _x29
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  exact c4853 h _x34 h4 h5 _x2 h3
theorem c11311 (_x24 : p true 0 3) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c815 h t _x29 _x38 _x40 _x34 _x36
  have h1 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 _x36 t _x40 _x38
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c29 h _x24 t _x28 _x34 _x40 _x38
  have h6 : ¬ p true 0 4 := fun t => c109 h t _x24 _x29 _x28 _x35 _x40
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c1148 h h5 _x23 h6 h3 h0 _x39 h1 t)
  have h9 : ¬ p false 3 4 := fun t => c516 h h4 h7 _x9 t h2 _x21
  have h10 : ¬ p true 3 4 := fun t => c789 h _x29 _x28 _x36 h8 _x40 t
  exact c16 h h9 h10
theorem c11312 (_x35 : p true 2 5) (_x40 : p true 4 5) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x15 : p false 2 6) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 _x36 t _x40 _x38
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 1 5 := fun t => c462 h h1 _x2 _x15 h3 _x9 t
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c11310 h t h5 _x40 _x2 _x28 _x38 _x34 _x29
  have h7 : ¬ p true 1 6 := fun t => c815 h t _x29 _x38 _x40 _x34 _x36
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p true 0 3 := fun t => c11311 h t _x35 h6 _x40 _x21 _x39 _x28 _x36 _x9 _x38 _x34 _x29
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c220 h h10 _x2 _x15 h8 _x9 t
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 _x36 t _x40 h12
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1153 h t h6 h9 h0 h7 _x39 h2 h13)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c1138 h h6 h9 t h0 h7 _x39 h2 h13)
  exact c43 h h15 h14 _x29 _x38 _x35 _x34
theorem c11313 (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11308 h t _x7 _x15 _x17 _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c11309 h t _x21 h0 _x7 _x15 _x17 _x27 _x29
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c785 h _x29 h2 h3 t h12 h6
  have h14 : ¬ p true 1 6 := fun t => c815 h t _x29 h6 h12 h7 h3
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 1 5 := fun t => c462 h h10 h1 _x15 h15 h5 t
  have h18 : ¬ p true 2 5 := fun t => c11312 h t h12 _x21 _x39 h1 h2 _x15 h3 h5 h6 h7 _x29
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 0 1 := fun t => c402 h h10 t h5 h15 _x15 h19
  have h21 : ¬ p false 0 4 := fun t => c472 h h10 t h5 h16 _x15 h19
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h24 : ¬ p true 2 3 := fun t => c25 h h23 h22 h2 t h6 h12
  have h25 : ¬ p true 0 3 := fun t => c29 h t h22 h2 h7 h12 h6
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h27 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h25)
  exact c7504 h h20 h15 h26 h27 h17 h10 h19 h11 _x21 h4 h8
theorem c11314 (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11308 h t _x7 _x15 _x17 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p false 5 6 := fun t => c11313 h t _x39 _x7 _x15 _x17 _x27 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c765 h _x29 h1 h6 t h11 h5
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c462 h h8 h0 _x15 h13 h4 t
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c805 h h15 _x29 t h6 h2 h11
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 0 1 := fun t => c172 h h0 t h4 h17 h9 _x15
  have h19 : ¬ p false 4 5 := fun t => c658 h h8 h0 _x15 h9 h17 t
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h22 : ¬ p true 0 3 := fun t => c29 h t h20 h1 h6 h21 h5
  have h23 : ¬ p true 1 6 := fun t => c815 h t _x29 h5 h21 h6 h2
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  exact c220 h h24 h0 _x15 h25 h4 h17
theorem c11315 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11314 h t _x7 _x15 _x17 _x27 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11308 h t _x7 _x15 _x17 _x27 _x29)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c11237 h _x21 _x19 t _x7 _x15 _x17 _x27 _x29
  have h9 : ¬ p false 1 6 := fun t => c458 h h7 h1 _x15 t h4 _x19
  have h10 : ¬ p false 3 6 := fun t => c11309 h _x19 _x21 t _x7 _x15 _x17 _x27 _x29
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h12 : ¬ p false 2 3 := fun t => c11226 h _x19 t h8 _x7 _x15 _x17 _x27 _x29
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h14 : ¬ p true 0 4 := fun t => c163 h t h11 _x29 h0 h2 h5
  have h15 : ¬ p false 3 4 := fun t => c11204 h t h0 _x19 _x21 h13 _x7 h8 _x15 h12 _x17 _x27 _x29
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c1222 h h8 _x7 t h9 h12 h15 _x17 h10)
  exact c464 h h16 h1 _x15 _x21 h17 h4
theorem c11316 (_x40 : p true 4 5) (_x39 : p true 3 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x15 : p false 2 6) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 _x36 t _x40 _x38
  have h3 : ¬ p true 1 5 := fun t => c819 h t _x29 _x39 _x36 _x34 _x40
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  exact c462 h h1 _x2 _x15 h4 _x9 h5
theorem c11317 (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c11308 h t _x7 _x15 _x17 _x27 _x29)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11314 h t _x7 _x15 _x17 _x27 _x29)
  have h10 : ¬ p true 4 5 := fun t => c11316 h t h9 h8 h7 _x15 h0 h2 h3 h4 _x29
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c458 h h6 h8 _x15 t h2 h11
  have h13 : ¬ p false 5 6 := fun t => c11315 h h11 t _x7 _x15 _x17 _x27 _x29
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : ¬ p true 1 4 := fun t => c817 h t _x29 h3 h15 h0 h4
  have h17 : ¬ p true 4 6 := fun t => c765 h _x29 h7 h4 t h15 h3
  have h18 : ¬ p true 3 4 := fun t => c755 h h14 h7 h4 t h3 h15
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c11077 h h18 h10 h16 h17 h15 t h3 h0 h7 _x27 h5)
  have h21 : ¬ p false 1 5 := fun t => c462 h h6 h8 _x15 h19 h2 t
  have h22 : ¬ p true 1 5 := fun t => c11030 h h20 h15 h17 h16 t h10 h18 h9 h3 h0 h7 _x27 h5
  exact c10 h h21 h22
theorem c11318 (_x21 : p false 5 6) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h0 _x29 t _x17)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c11317 h t _x15 _x17 _x27 _x29)
  have h6 : ¬ p false 4 5 := fun t => c498 h h2 h4 t h1 h5 _x15
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 h8 h7 h9
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c5792 h t _x29 h8 _x23
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h15 : ¬ p false 0 4 := fun t => c468 h h4 t h1 h5 _x15 _x21
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c73 h h16 _x23 t _x29 h8 h7
  have h18 : ¬ p true 3 6 := fun t => c661 h h16 _x23 h14 t h8 h7
  have h19 : ¬ p true 1 5 := fun t => c85 h h16 _x23 h13 _x29 t h7
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h22 : ¬ p false 3 4 := fun t => c516 h h4 h11 h1 t h20 _x21
  have h23 : ¬ p false 0 3 := fun t => c368 h h4 t h20 _x15 h5 h21
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h26 : ¬ p true 5 6 := fun t => c667 h h16 _x23 h14 t h8 h24
  have h27 : ¬ p true 4 6 := fun t => c665 h h25 _x23 h14 t h7 h8
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c1398 h h10 h17 t h19 _x27 h18 h27 h26)
  have h29 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h27)
  have h30 : ¬ p true 2 5 := fun t => c10511 h _x23 h16 _x21 h7 _x15 h11 h28 h5 t _x29
  have h31 : ¬ p false 2 5 := fun t => c494 h h2 h4 t h5 h1 h29
  exact c14 h h31 h30
theorem c11319 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c498 h _x6 _x5 t _x9 _x7 _x15
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : ¬ p false 0 3 := fun t => c368 h _x5 t _x18 _x15 _x7 _x10
  have h3 : ¬ p false 3 4 := fun t => c612 h _x6 _x5 _x10 _x9 t _x18
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  exact c669 h h4 _x23 _x36 _x42 h1 h5
theorem c11320 (_x31 : p true 1 5) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c799 h _x31 _x29 _x33 _x36 t _x40
  have h1 : ¬ p true 3 4 := fun t => c805 h _x31 _x29 t _x34 _x36 _x42
  have h2 : ¬ p true 0 3 := fun t => c97 h t _x23 _x34 _x40 _x31 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  exact c152 h h5 _x1 _x7 _x15 h3 h4
theorem c11321 (_x23 : p true 0 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c11317 h t _x15 _x17 _x27 _x29)
  have h9 : ¬ p false 4 5 := fun t => c498 h h5 h7 t h4 h8 _x15
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c815 h t _x29 h0 h10 h2 h1
  have h12 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h13 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 h0 h10 h2
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h16 : ¬ p false 5 6 := fun t => c11318 h t _x23 _x15 _x17 _x27 _x29
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c817 h t _x29 h0 h17 h1 h2
  have h19 : ¬ p true 1 5 := fun t => c11320 h t h17 h15 h14 _x23 h10 h8 _x15 h1 h2 _x29
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c11319 h h20 t h17 _x23 h8 _x15 h1 h4 h5 h7
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h23 : ¬ p true 1 2 := fun t => c11282 h t _x23 h22 h10 h8 _x15 h4 h0 h2 _x29
  have h24 : ¬ p true 0 4 := fun t => c661 h t _x23 h1 h22 h0 h10
  have h25 : ¬ p true 0 3 := fun t => c641 h t _x23 h2 h10 h17 h22
  exact c888 h h25 h24 h6 _x27 h23 h18 h19 h11
theorem c11322 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c11288 h t _x10 _x20 _x4 _x21 _x2 _x19 _x7 _x15 _x17 _x13 _x6 _x5)
  exact c370 h _x6 _x5 _x10 _x7 h0 _x18
theorem c11323 (_x39 : ¬ p true 3 6) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11317 h t _x15 _x17 _x27 _x29)
  have h7 : ¬ p false 4 5 := fun t => c498 h h3 h5 t h2 h6 _x15
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 0 2 := fun t => c11321 h t _x15 _x17 _x27 _x29
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c432 h h5 h11 h6 h2 t _x21
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c785 h _x29 t h0 h13 h8 h9
  have h15 : ¬ p false 0 4 := fun t => c468 h h5 t h2 h6 _x15 _x21
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h17 : ¬ p true 1 6 := fun t => c815 h t _x29 h9 h8 h16 h0
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h19 : ¬ p false 3 4 := fun t => c194 h h3 h11 h6 h2 t h18
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p false 1 5 := fun t => c11322 h t h18 h12 h15 _x21 h11 h7 h6 _x15 _x17 h1 h3 h5
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h23 : ¬ p true 2 3 := fun t => c799 h h22 _x29 t h0 h13 h8
  have h24 : ¬ p true 5 6 := fun t => c805 h h22 _x29 h20 h16 h0 t
  have h25 : ¬ p true 2 5 := fun t => c809 h h22 _x29 h20 h13 h0 t
  exact c1605 h h10 h14 h23 h25 _x27 h17 _x39 h24
theorem c11324 (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c11288 h t _x10 _x20 _x4 _x21 _x2 _x19 _x7 _x15 _x17 _x13 _x6 _x5)
  have h1 : ¬ p false 3 6 := fun t => c11322 h _x10 t _x20 _x4 _x21 _x2 _x19 _x7 _x15 _x17 _x13 _x6 _x5
  exact c11293 h _x10 h1 h0 _x20 _x4 _x21 _x19 _x7 _x15 _x17 _x13 _x6 _x5
theorem c11325 (_x21 : p false 5 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c11321 h t _x15 _x17 _x27 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c11317 h t _x15 _x17 _x27 _x29)
  have h8 : ¬ p false 4 5 := fun t => c498 h h4 h6 t h3 h7 _x15
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : ¬ p false 0 4 := fun t => c468 h h6 t h3 h7 _x15 _x21
  have h13 : ¬ p false 4 6 := fun t => c432 h h6 h1 h7 h3 t _x21
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c11323 h t _x21 _x15 _x17 _x27 _x29)
  have h15 : ¬ p true 1 5 := fun t => c819 h t _x29 h14 h10 h11 h9
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  exact c11324 h h16 h13 h6 h12 _x21 h1 h8 h7 _x15 _x17 h2 h4
theorem c11326 (_x18 : p false 3 6) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11317 h t _x15 _x17 _x27 _x29)
  have h7 : ¬ p false 4 5 := fun t => c498 h h3 h5 t h2 h6 _x15
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 0 2 := fun t => c11321 h t _x15 _x17 _x27 _x29
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c462 h h5 h11 _x15 t h2 _x10
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c785 h _x29 t h0 h13 h8 h9
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h16 : ¬ p false 5 6 := fun t => c11325 h t _x15 _x17 _x27 _x29
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c817 h t _x29 h9 h17 h0 h15
  have h19 : ¬ p true 1 6 := fun t => c815 h t _x29 h9 h8 h15 h0
  have h20 : ¬ p false 3 4 := fun t => c194 h h3 h11 h6 h2 t _x18
  have h21 : ¬ p false 2 3 := fun t => c370 h h3 h5 _x10 h6 t _x18
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : ¬ p true 1 5 := fun t => c805 h t _x29 h22 h15 h0 h17
  exact c10500 h h24 h10 h14 h18 h19 h8 h17 h0 h23 _x27 h4
theorem c11327 (_x10 : p false 1 5) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 5 6 := fun t => c11325 h t _x15 _x17 _x27 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 1 4 := fun t => c817 h t _x29 h2 h4 h0 h1
  have h6 : ¬ p true 0 2 := fun t => c11321 h t _x15 _x17 _x27 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h8 _x29 t _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c11317 h t _x15 _x17 _x27 _x29)
  have h14 : ¬ p false 4 5 := fun t => c498 h h10 h12 t h9 h13 _x15
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c815 h t _x29 h2 h15 h1 h0
  have h17 : ¬ p false 4 6 := fun t => c462 h h12 h7 _x15 t h9 _x10
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c785 h _x29 t h0 h18 h15 h2
  have h20 : ¬ p false 3 6 := fun t => c11326 h t _x10 _x15 _x17 _x27 _x29
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 1 5 := fun t => c819 h t _x29 h21 h0 h1 h15
  have h23 : ¬ p false 2 3 := fun t => c11297 h _x10 t h4 h7 h21 h15 _x15 h9 h2 h12
  have h24 : ¬ p true 2 3 := fun t => c10500 h h22 h6 h19 h5 h16 h15 h4 h0 t _x27 h11
  exact c12 h h23 h24
theorem c11328 (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c11317 h t _x15 _x17 _x27 _x29)
  have h8 : ¬ p false 4 5 := fun t => c498 h h4 h6 t h2 h7 _x15
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c11321 h t _x15 _x17 _x27 _x29
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c11325 h t _x15 _x17 _x27 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p false 1 5 := fun t => c11327 h t _x15 _x17 _x27 _x29
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c819 h h15 _x29 t h0 h3 h9
  have h17 : ¬ p true 3 4 := fun t => c805 h h15 _x29 t h3 h0 h13
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  exact c194 h h4 h11 h7 h2 h19 h18
theorem c11329 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c612 h _x6 _x5 _x10 _x9 t _x18
  have h1 : ¬ p false 1 3 := fun t => c618 h _x6 _x5 _x19 _x9 t _x18
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c1431 h _x2 _x7 _x13 _x15 t h1 h0 _x17)
  have h3 : ¬ p false 0 1 := fun t => c520 h h2 t _x9 _x19 _x21 _x18
  have h4 : ¬ p false 1 6 := fun t => c578 h _x5 h2 _x18 t _x9 _x19
  have h5 : ¬ p false 0 4 := fun t => c584 h t h2 _x18 _x21 _x10 _x9
  have h6 : ¬ p false 4 6 := fun t => c582 h _x5 h2 _x18 t _x9 _x10
  exact c1280 h h3 _x7 h1 h4 h5 _x13 h0 h6
theorem c11330 (_x21 : p false 5 6) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c612 h h0 h4 _x10 h2 t _x18
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h7 h8
  have h10 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h11 : ¬ p false 4 5 := fun t => c11329 h t _x21 _x18 _x10 _x7 _x2 h10 h2 _x17 h1 h0 h4
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p false 0 3 := fun t => c10301 h _x10 h11 t _x2 h5 h10 h2 _x21 _x18 _x7 h9 h4
  have h14 : ¬ p true 0 4 := fun t => c73 h t h8 h6 _x29 h7 h12
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c1431 h _x2 _x7 h1 h10 h13 t h5 _x17)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  exact c588 h h4 h16 h2 h15 _x18 _x21
theorem c11331 (_x18 : p false 3 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c612 h h8 h10 _x10 h5 t _x18
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 5 6 := fun t => c11330 h t _x18 _x10 _x7 _x2 _x17 _x27 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c667 h t h1 h3 h14 h6 h12
  have h16 : ¬ p true 0 1 := fun t => c281 h h1 t _x29 h6 h14 h3
  have h17 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h7 t h14 h6
  have h18 : ¬ p true 4 5 := fun t => c789 h _x29 h0 h3 h14 t h12
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  exact c9146 h h11 h19 h21 h4 _x7 _x2 h20 h8 _x17 h2 _x10 h22
theorem c11332 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c11331 h t _x10 _x7 _x2 _x17 _x27 _x29
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c8418 h _x17 _x21 h1 t _x16 _x10 _x29
  have h8 : ¬ p false 1 3 := fun t => c610 h h4 h6 _x10 t _x16 _x20
  exact c1429 h _x2 _x7 h3 h2 h7 h8 _x17 h0
theorem c11333 (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1427 h _x2 _x7 _x13 _x15 t _x16 _x17 _x18)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c1428 h _x2 _x7 _x13 _x15 t _x16 _x17 _x18)
  exact c550 h _x6 h1 h0 _x9 _x19 _x21
theorem c11334 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c11331 h t _x10 _x7 _x2 _x17 _x27 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c11333 h t _x19 _x21 h0 _x7 _x2 h3 h5 _x17 h4 h7)
  have h9 : ¬ p false 0 3 := fun t => c8418 h _x17 _x21 h2 t h8 _x10 _x29
  have h10 : ¬ p false 4 6 := fun t => c11332 h h8 t _x21 _x10 _x7 _x2 _x17 _x27 _x29
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c1429 h _x2 _x7 h4 h3 h9 t _x17 h0)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h14 : ¬ p true 0 1 := fun t => c149 h h11 t h2 h6 h13 h1
  have h15 : ¬ p false 0 1 := fun t => c502 h h7 t h12 h8 _x19 _x21
  exact c1 h h15 h14
theorem c11335 (_x21 : p false 5 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c11331 h t _x10 _x7 _x2 _x17 _x27 _x29
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c11334 h t _x21 _x10 _x7 _x2 _x17 _x27 _x29
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c785 h _x29 h1 h3 t h10 h6
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c11332 h t h12 _x21 _x10 _x7 _x2 _x17 _x27 _x29
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c1427 h _x2 _x7 h4 h2 t h13 _x17 h0)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c1428 h _x2 _x7 h4 h2 t h13 _x17 h0)
  exact c552 h h8 h15 h14 h5 h12 _x21
theorem c11336 (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c755 h _x32 _x28 _x34 t _x38 _x42
  have h1 : ¬ p true 0 3 := fun t => c321 h t _x23 _x28 _x32 _x42 _x38
  exact c1043 h _x22 h1 _x26 _x27 _x30 h0 _x40 _x41
theorem c11337 (_x16 : p false 3 4) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c610 h _x6 _x5 _x10 t _x16 _x20
  have h1 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 _x19 _x10 _x11
  exact c1429 h _x2 _x7 _x13 _x15 h1 h0 _x17 _x18
theorem c11338 (_x11 : p false 1 6) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c11337 h t _x11 _x20 _x19 _x18 _x10 _x7 _x2 _x15 _x17 _x13 _x6 _x5
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1427 h _x2 _x7 _x13 _x15 t h0 _x17 _x18)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c1428 h _x2 _x7 _x13 _x15 t h0 _x17 _x18)
  exact c554 h _x6 h2 h1 _x10 _x19 _x20
theorem c11339 (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c11331 h t _x10 _x7 _x2 _x17 _x27 _x29
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p false 5 6 := fun t => c11335 h t _x10 _x7 _x2 _x17 _x27 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c817 h t _x29 h4 h13 h3 h6
  have h15 : ¬ p true 0 1 := fun t => c281 h h1 t _x29 h4 h13 h3
  have h16 : ¬ p true 4 5 := fun t => c761 h _x29 h0 h6 t h13 h11
  have h17 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h6 t h13 h4
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : ¬ p true 1 6 := fun t => c11336 h t h17 h16 h15 h14 h13 h0 h1 h4 h6 _x27 h8
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  exact c11338 h h21 h19 h9 h18 h10 _x10 _x7 _x2 h2 _x17 h5 h7
theorem c11340 (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 1 3 := fun t => c618 h h0 h4 h5 h2 t _x18
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h8 h9
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c1175 h _x1 h6 _x10 t _x2 h10 h1 h12)
  have h17 : ¬ p true 0 4 := fun t => c63 h t h15 h7 h8 h11 h14
  have h18 : ¬ p true 0 3 := fun t => c10945 h h9 _x40 t _x39 h17 h7 h8 h15 h13 _x27 _x29
  have h19 : ¬ p false 0 3 := fun t => c578 h h4 t _x18 h16 h2 h5
  exact c3 h h19 h18
theorem c11341 (_x1 : p false 0 1) (_x8 : ¬ p false 1 3) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c520 h t _x1 _x9 _x19 _x21 _x18
  have h1 : ¬ p false 3 4 := fun t => c516 h _x5 _x1 _x9 t _x18 _x21
  exact c1431 h _x2 _x7 _x13 _x15 h0 _x8 h1 _x17
theorem c11342 (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c11339 h t _x7 _x2 _x17 _x27 _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h5 _x29 t _x17)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p false 1 3 := fun t => c618 h h8 h10 h11 h6 t _x18
  have h13 : ¬ p false 0 1 := fun t => c11341 h t h12 h11 _x21 _x18 _x7 _x2 h3 h6 _x17 h5 h10
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c11340 h h13 t _x40 _x18 h0 _x2 _x17 _x27 _x29)
  exact c293 h h2 h14 h1 h7 h15 h4
theorem c11343 (_x21 : p false 5 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c11339 h t _x7 _x2 _x17 _x27 _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h5 _x29 t _x17)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11342 h t _x21 _x18 _x7 _x2 _x17 _x27 _x29)
  have h12 : ¬ p true 1 6 := fun t => c815 h t _x29 h7 h11 h8 h4
  have h13 : ¬ p true 0 1 := fun t => c45 h h3 t _x29 h7 h11 h8
  have h14 : ¬ p true 4 6 := fun t => c785 h _x29 h2 h4 t h11 h7
  have h15 : ¬ p true 0 4 := fun t => c73 h t h3 h2 _x29 h7 h11
  have h16 : ¬ p true 3 6 := fun t => c819 h h1 _x29 t h4 h8 h11
  have h17 : ¬ p true 0 3 := fun t => c97 h t h3 h8 h11 h1 _x29
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c1143 h h13 h17 h15 h9 h12 h16 h14 t)
  have h20 : ¬ p false 3 4 := fun t => c516 h h10 h18 h6 t _x18 _x21
  have h21 : ¬ p true 3 4 := fun t => c789 h _x29 h2 h4 h19 h11 t
  exact c16 h h20 h21
theorem c11344 (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c11339 h t _x7 _x2 _x17 _x27 _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 h4
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c11343 h t _x18 _x7 _x2 _x17 _x27 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c1532 h _x2 _x7 h5 h7 h0 _x17 t h11)
  have h14 : ¬ p true 1 4 := fun t => c817 h t _x29 h3 h12 h6 h8
  have h15 : ¬ p true 0 1 := fun t => c281 h h4 t _x29 h3 h12 h6
  have h16 : ¬ p true 4 6 := fun t => c765 h _x29 h2 h8 t h12 h3
  have h17 : ¬ p true 3 4 := fun t => c805 h h1 _x29 t h8 h6 h12
  have h18 : ¬ p true 0 3 := fun t => c345 h t h4 h6 h12 h1 _x29
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c1043 h h15 h18 h9 _x27 h14 h17 t h16)
  have h22 : ¬ p false 1 6 := fun t => c538 h h10 h19 t _x18 h20 h13
  have h23 : ¬ p true 1 6 := fun t => c815 h t _x29 h3 h21 h8 h6
  exact c11 h h22 h23
theorem c11345 (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 1 5 := fun t => c11339 h t _x7 _x2 _x17 _x27 _x29
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p false 3 6 := fun t => c11344 h t _x7 _x2 _x17 _x27 _x29
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c819 h h12 _x29 h14 h2 h6 t
  have h16 : ¬ p true 1 4 := fun t => c833 h h12 t h6 h2 h14 h5
  have h17 : ¬ p true 0 1 := fun t => c293 h h0 t h12 h5 h14 h2
  have h18 : ¬ p true 4 6 := fun t => c763 h h12 h10 h6 t h14 h5
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h20 : ¬ p true 5 6 := fun t => c11240 h h12 h16 h15 h14 h0 h17 h18 t h10 h6 _x27 h8
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c11333 h t h19 h23 h13 _x7 _x2 h1 h4 _x17 h3 h7)
  have h25 : ¬ p false 1 3 := fun t => c504 h h9 h21 t h24 h22 h23
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c1429 h _x2 _x7 h3 h1 t h25 _x17 h13)
  have h27 : ¬ p false 1 6 := fun t => c564 h h9 h26 h24 h4 t h23
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h27 t)
  have h29 : ¬ p true 3 4 := fun t => c857 h h28 h12 h5 t h6 h2
  have h30 : ¬ p true 0 3 := fun t => c341 h t h0 h2 h28 h12 h5
  exact c1043 h h17 h30 h8 _x27 h16 h29 h15 h18
theorem c11346 (_x20 : p false 4 6) (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c612 h _x6 _x5 _x10 _x9 t _x18
  have h1 : ¬ p false 2 5 := fun t => c494 h _x6 _x5 t _x7 _x9 _x20
  have h2 : ¬ p false 0 3 := fun t => c582 h _x5 t _x18 _x20 _x9 _x10
  exact c1421 h _x2 _x13 h1 _x15 h2 _x8 h0 _x17
theorem c11347 (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c612 h h0 h4 _x10 h2 t _x18
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c11345 h t _x2 _x17 _x27 _x29)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p false 1 3 := fun t => c618 h h0 h4 h13 h2 t _x18
  have h15 : ¬ p false 4 6 := fun t => c11346 h t h14 _x10 _x18 h7 _x2 h9 h2 _x17 h1 h0 h4
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c161 h h8 t _x29 h6 h16 h10
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c520 h t h18 h2 h13 _x21 _x18
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c1421 h _x2 h1 t h9 h19 h14 h5 _x17)
  have h22 : ¬ p true 1 4 := fun t => c225 h h20 h8 h10 h16 t _x29
  have h23 : ¬ p true 5 6 := fun t => c645 h h20 h8 h12 h16 t h11
  have h24 : ¬ p true 1 6 := fun t => c217 h h20 h8 h12 h16 t _x29
  have h25 : ¬ p false 0 4 := fun t => c466 h h0 t h2 h7 h21 _x21
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h25 t)
  have h27 : ¬ p true 2 5 := fun t => c693 h h26 h20 h11 t h10 h16
  have h28 : ¬ p true 1 2 := fun t => c229 h h26 h20 _x29 t h10 h16
  exact c1349 h h17 h28 h22 h24 h3 h27 _x40 h23
theorem c11348 (_x19 : p false 4 5) (_x11 : p false 1 6) (_x40 : p true 4 5) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 1 3 := fun t => c618 h _x6 _x5 _x19 _x9 t _x18
  have h3 : ¬ p false 0 3 := fun t => c578 h _x5 t _x18 _x11 _x9 _x19
  have h4 : ¬ p false 4 6 := fun t => c11346 h t h2 _x10 _x18 _x7 _x2 _x15 _x9 _x17 _x13 _x6 _x5
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  exact c665 h h5 h0 _x36 h6 _x40 h1
theorem c11349 (_x20 : p false 4 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11347 h t _x21 _x10 _x18 _x2 _x17 _x27 _x29)
  have h4 : ¬ p true 0 1 := fun t => c45 h h0 t _x29 h1 h3 h2
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h6 _x29 t _x17)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c612 h h5 h9 _x10 h7 t _x18
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c11345 h t _x2 _x17 _x27 _x29)
  have h13 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h15 : ¬ p false 2 5 := fun t => c494 h h5 h9 t h12 h7 _x20
  have h16 : ¬ p false 0 3 := fun t => c582 h h9 t _x18 _x20 h7 _x10
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c11346 h _x20 t _x10 _x18 h12 _x2 h13 h7 _x17 h6 h5 h9)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h20 : ¬ p false 0 4 := fun t => c588 h h9 t h7 h17 _x18 _x21
  have h21 : ¬ p true 1 4 := fun t => c105 h h19 h0 h18 h3 t _x29
  have h22 : ¬ p true 5 6 := fun t => c669 h h19 h0 h14 t h3 h11
  have h23 : ¬ p true 4 6 := fun t => c665 h h19 h0 h14 t h3 h1
  have h24 : ¬ p true 1 5 := fun t => c97 h h19 h0 h2 h3 t _x29
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h26 : ¬ p true 1 2 := fun t => c73 h h25 h0 t _x29 h1 h3
  have h27 : ¬ p true 3 6 := fun t => c661 h h25 h0 h14 t h1 h3
  exact c9061 h h22 h1 h27 h4 h21 h11 h25 h26 h18 h24 h23
end A5.SevenCert
