import A5Seven027
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c6208 (_x11 : p false 1 6) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 1 4 := fun t => c456 h _x4 _x2 _x14 _x21 _x11 t
  have h4 : ¬ p false 1 2 := fun t => c440 h _x4 _x2 t _x11 _x21 _x19
  have h5 : ¬ p false 1 3 := fun t => c560 h _x4 _x3 t _x11 _x21 _x19
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c1386 h _x1 h4 h5 h3 _x6 t _x18 _x20)
  have h8 : ¬ p true 3 4 := fun t => c143 h h2 h1 h6 _x33 t h0
  have h9 : ¬ p false 3 4 := fun t => c668 h _x3 _x2 h7 _x21 _x19 t
  exact c16 h h9 h8
theorem c6209 (_x16 : p false 3 4) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 2 6 := fun t => c668 h _x3 _x2 t _x21 _x19 _x16
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p true 1 5 := fun t => c291 h h1 h0 t _x38 _x33 h3
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p false 1 3 := fun t => c98 h _x4 _x2 _x14 h5 t _x16
  have h7 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 _x14 h5 t _x16
  have h8 : ¬ p false 1 2 := fun t => c80 h _x3 _x2 t h5 _x19 _x16
  exact c1386 h _x1 h8 h6 h7 _x6 h2 _x18 _x20
theorem c6210 (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 2 4 := fun t => c155 h h3 h2 _x29 h0 t h4
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 4 5 := fun t => c507 h h3 h2 _x29 h7 t h4
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c640 h _x3 h11 h6 h9 _x21 t
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c6206 h t _x3 h4 _x21 h1 _x12 _x17 _x6 _x29)
  have h14 : ¬ p false 1 6 := fun t => c6208 h t h13 h12 _x3 h9 _x20 _x21 h1 _x14 h0 h11 _x6
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p false 3 4 := fun t => c6209 h t h13 h12 _x3 h9 _x20 _x21 h1 _x14 h0 h11 h7 _x6
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c143 h h3 h2 t h0 h17 h4
  have h19 : ¬ p true 1 5 := fun t => c527 h h3 h2 t h7 h17 h4
  have h20 : ¬ p true 0 5 := fun t => c543 h t h2 h15 h4 h17 h7
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h23 : ¬ p false 1 3 := fun t => c108 h h13 _x3 t h21 _x14 h9
  have h24 : ¬ p false 1 4 := fun t => c4199 h _x20 h14 _x17 _x12 t h16 h23 h21 _x6 h22 h13
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h26 : ¬ p true 5 6 := fun t => c515 h h3 h2 h25 h17 h7 t
  have h27 : ¬ p true 2 6 := fun t => c171 h h3 h2 h25 h17 h0 t
  exact c1549 h h10 h18 h5 h27 h20 h19 h8 h26
theorem c6211 (_x30 : p true 1 4) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c155 h _x27 _x22 _x29 _x33 t _x41
  have h1 : ¬ p true 4 5 := fun t => c507 h _x27 _x22 _x29 _x38 t _x41
  have h2 : ¬ p true 0 5 := fun t => c615 h _x27 t _x38 _x29 _x30 _x41
  have h3 : ¬ p true 1 2 := fun t => c235 h _x27 _x24 _x33 t _x30 _x41
  have h4 : ¬ p true 5 6 := fun t => c525 h _x24 _x22 _x30 _x41 t _x38
  have h5 : ¬ p true 1 5 := fun t => c571 h _x27 _x24 _x38 t _x30 _x41
  have h6 : ¬ p true 2 6 := fun t => c175 h _x24 _x22 _x30 _x41 t _x33
  exact c1549 h _x23 h3 h0 h6 h2 h5 h1 h4
theorem c6212 (_x10 : p false 1 5) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c464 h _x4 _x2 t _x21 _x10 _x9
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1731 h _x3 t _x12 _x17 _x6 _x11 h0 _x20)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c1721 h _x3 _x12 t _x17 _x6 _x11 h0 _x20)
  exact c98 h _x4 _x2 _x14 _x10 h1 h2
theorem c6213 (_x7 : p false 1 2) (_x25 : ¬ p true 0 4) (_x4 : p false 0 4) (_x30 : ¬ p true 1 4) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p false 1 6 := fun t => c440 h _x4 h5 _x7 t _x21 h2
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p false 1 5 := fun t => c6212 h t h8 _x4 h0 _x3 _x20 _x21 _x14 _x12 h5 _x17 _x6
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c359 h h7 h1 h4 t h11 h9
  have h13 : ¬ p true 3 4 := fun t => c527 h h7 _x22 h11 h6 t h3
  have h14 : ¬ p true 2 6 := fun t => c291 h h7 _x22 h11 h6 h4 t
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c1501 h _x23 t h12 h14 _x25 _x30 h13 _x40)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : ¬ p true 0 5 := fun t => c381 h h7 t h6 h4 h15 h9
  have h18 : ¬ p false 0 5 := fun t => c468 h t _x4 h0 _x7 h16 _x21
  exact c5 h h18 h17
theorem c6214 (_x4 : p false 0 4) (_x30 : ¬ p true 1 4) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 1 6 := fun t => c456 h _x4 h4 _x14 _x21 t h0
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 1 5 := fun t => c6212 h t h7 _x4 h0 _x3 _x20 _x21 _x14 _x12 h4 _x17 _x6
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c573 h t h1 h5 h10 h8 h2
  have h12 : ¬ p true 3 4 := fun t => c527 h h6 h3 h10 h5 t h2
  have h13 : ¬ p false 1 2 := fun t => c6213 h t h11 _x4 _x30 _x3 _x40 _x20 _x21 h3 _x14 _x12 _x23 _x17 _x6
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c1224 h _x1 h13 h9 h7 _x3 _x12 _x17 t)
  exact c654 h _x4 h4 _x14 _x21 h15 h14
theorem c6215 (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c573 h _x25 _x24 _x38 _x31 t _x41
  have h1 : ¬ p true 3 6 := fun t => c529 h _x25 _x22 _x31 _x38 t _x41
  have h2 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 _x31 _x38 t _x41
  exact c1837 h _x30 _x34 h2 _x40 h0 _x36 h1 _x42
theorem c6216 (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 4 5 := fun t => c507 h h0 h3 _x29 h1 t h4
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 2 4 := fun t => c155 h h0 h3 _x29 h6 t h4
  have h8 : ¬ p false 0 3 := fun t => c6210 h t _x20 _x21 _x14 _x12 _x17 _x6 _x29
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h11 : ¬ p true 1 4 := fun t => c6211 h t h9 h4 h3 h6 h10 h1 h0 _x29
  have h12 : ¬ p false 0 4 := fun t => c6214 h t h11 h8 h5 _x20 _x21 h2 _x14 _x12 h10 _x17 _x6
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c157 h h13 h3 _x29 h6 t h4
  have h15 : ¬ p true 5 6 := fun t => c509 h h13 h3 _x29 h1 t h4
  have h16 : ¬ p true 1 5 := fun t => c6215 h t h15 h14 h13 h11 h9 h7 h5 h4 h3 h1 h0
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h22 : ¬ p false 1 3 := fun t => c804 h h17 t _x16 h20 h18 _x21
  have h23 : ¬ p false 3 6 := fun t => c840 h h17 h19 _x16 t h18 _x14
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c969 h h2 h12 t _x6 h22 _x12 _x17 h23)
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h26 : ¬ p false 1 6 := fun t => c444 h h24 h21 h20 h19 t _x21
  have h27 : ¬ p true 1 2 := fun t => c145 h h13 h3 t h6 h25 h4
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h26 t)
  have h29 : p true 0 5 := Classical.byContradiction (fun t => c1549 h h10 h27 h7 h14 t h16 h5 h15)
  exact c607 h h29 h13 h4 h28 _x29 h1
theorem c6217 (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : ¬ p true 4 5 := fun t => c507 h h6 h1 _x29 h5 t h7
  have h9 : ¬ p true 2 4 := fun t => c155 h h6 h1 _x29 h2 t h7
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c6210 h t _x20 _x21 _x14 _x12 _x17 _x6 _x29
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c6211 h t h12 h7 h1 h2 h3 h5 h6 _x29
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c6214 h t h13 h11 h8 _x20 _x21 h0 _x14 _x12 h3 _x17 _x6
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 2 6 := fun t => c157 h h16 h1 _x29 h2 t h7
  have h18 : ¬ p true 5 6 := fun t => c509 h h16 h1 _x29 h5 t h7
  have h19 : ¬ p true 1 5 := fun t => c6215 h t h18 h17 h16 h13 h12 h9 h8 h7 h1 h5 h6
  have h20 : ¬ p false 3 4 := fun t => c6216 h t _x20 _x21 _x14 _x12 _x17 _x6 _x29
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h22 : ¬ p true 1 2 := fun t => c143 h h6 h1 t h2 h21 h7
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c1549 h h3 h22 h9 h17 t h19 h8 h18)
  have h24 : ¬ p true 1 6 := fun t => c607 h h23 h16 h7 t _x29 h5
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h26 : ¬ p false 0 5 := fun t => c444 h t h4 h10 h14 h25 _x21
  have h27 : p false 3 6 := Classical.byContradiction (fun t => c967 h h0 h15 h26 _x6 _x12 h20 _x17 t)
  have h28 : p false 1 3 := Classical.byContradiction (fun t => c971 h h0 h15 h26 _x6 t _x12 h20 _x17)
  exact c824 h h14 h28 h27 _x21 _x14 h10
theorem c6218 (_x41 : p true 4 6) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c6217 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h2 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 4 5 := fun t => c507 h h8 h3 _x29 h7 t _x41
  have h10 : ¬ p true 2 4 := fun t => c155 h h8 h3 _x29 h4 t _x41
  have h11 : ¬ p false 0 3 := fun t => c6206 h _x4 t _x41 _x21 h2 _x12 _x17 _x6 _x29
  have h12 : ¬ p true 2 6 := fun t => c157 h h0 h3 _x29 h4 t _x41
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h17 : ¬ p true 1 4 := fun t => c6211 h t h15 _x41 h3 h4 h5 h7 h8 _x29
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c5897 h h18 h13 h1 _x21 _x10 h16 h6 h2 h14 t _x12 _x17 _x6)
  have h20 : ¬ p false 0 5 := fun t => c462 h t h6 h16 h1 h18 _x10
  have h21 : ¬ p false 1 3 := fun t => c804 h _x10 t h19 h14 h16 _x21
  have h22 : ¬ p false 3 6 := fun t => c840 h _x10 h18 h19 t h16 _x14
  exact c969 h h2 _x4 h20 _x6 h21 _x12 _x17 h22
theorem c6219 (_x9 : p false 1 4) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c5897 h _x9 _x19 _x20 _x21 _x10 _x15 _x2 _x1 _x13 t _x12 _x17 _x6)
  have h1 : ¬ p false 0 5 := fun t => c462 h t _x2 _x15 _x20 _x9 _x10
  have h2 : ¬ p false 1 3 := fun t => c804 h _x10 t h0 _x13 _x15 _x21
  have h3 : ¬ p false 3 6 := fun t => c840 h _x10 _x9 h0 t _x15 _x14
  exact c969 h _x1 _x4 h1 _x6 h2 _x12 _x17 h3
theorem c6220 (_x18 : ¬ p false 3 6) (_x8 : ¬ p false 1 3) (_x42 : ¬ p true 5 6) (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x4 : ¬ p false 0 4) (_x31 : ¬ p true 1 5) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c969 h _x1 _x4 t _x6 _x8 _x12 _x17 _x18)
  have h9 : ¬ p true 1 2 := fun t => c251 h h6 h1 _x30 t h3 h7
  have h10 : ¬ p false 1 6 := fun t => c448 h h8 h4 h0 _x20 t h2
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c1549 h _x23 h9 _x34 _x36 t _x31 _x40 _x42)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  exact c593 h h11 h1 _x30 h12 h7 h5
theorem c6221 (_x16 : p false 3 4) (_x42 : ¬ p true 5 6) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x4 : ¬ p false 0 4) (_x31 : ¬ p true 1 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 1 4 := fun t => c6219 h t h4 h3 h2 _x4 h1 _x20 _x21 _x1 _x14 _x12 h0 _x17 _x6
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c668 h t h0 h3 _x21 h2 _x16
  have h8 : ¬ p false 1 3 := fun t => c804 h h1 t _x16 h4 h3 _x21
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c6220 h t h8 _x42 h6 _x34 _x36 _x40 _x4 _x31 _x20 _x1 _x12 _x23 _x17 _x6)
  have h10 : ¬ p false 1 2 := fun t => c756 h h1 t h4 _x16 h9 _x21
  have h11 : ¬ p false 0 5 := fun t => c636 h t h0 h4 _x16 h9 _x21
  have h12 : ¬ p false 1 6 := fun t => c852 h t h1 _x14 h4 _x16 h9
  exact c865 h h7 _x4 h11 _x6 h10 h8 h5 h12
theorem c6222 (_x32 : p true 1 6) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c261 h _x27 _x25 _x37 _x33 t _x32
  have h1 : ¬ p true 0 5 := fun t => c617 h _x27 t _x38 _x37 _x30 _x32
  exact c1549 h _x23 h0 _x34 _x36 h1 _x31 _x40 _x42
theorem c6223 (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x4 : ¬ p false 0 4) (_x31 : ¬ p true 1 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c6217 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h5 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p false 1 4 := fun t => c6219 h t h11 h0 h1 _x4 h3 h4 _x21 h5 _x14 _x12 h8 _x17 _x6
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c587 h h10 h2 h13 _x29 h9 t
  have h15 : ¬ p false 3 4 := fun t => c6221 h t h14 _x34 _x36 _x40 _x4 _x31 h4 _x21 h5 _x14 _x12 h7 _x17 _x6
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c6222 h t h16 h14 h13 _x34 _x36 _x40 h2 _x31 h6 h7 h9 h10
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c448 h t h8 h11 h4 h18 h3
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c967 h h5 _x4 h19 _x6 _x12 h15 _x17 t)
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c971 h h5 _x4 h19 _x6 t _x12 h15 _x17)
  exact c818 h h3 h21 h20 h0 h11 h1
theorem c6224 (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c47 h t _x22 _x30 _x34 _x33 _x38
  have h1 : ¬ p true 3 6 := fun t => c167 h _x27 _x22 _x30 _x34 _x33 t
  exact c1902 h h0 _x31 _x35 _x40 _x32 _x36 h1 _x41
theorem c6225 (_x18 : p false 3 6) (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c774 h _x9 _x7 _x14 _x21 _x18 t
  have h1 : ¬ p false 1 3 := fun t => c820 h _x9 t _x18 _x15 _x14 _x19
  exact c971 h _x1 _x4 _x5 _x6 h1 _x12 h0 _x17
theorem c6226 (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c6225 h t _x7 _x5 _x9 _x15 _x19 _x4 _x21 _x1 _x14 _x12 _x17 _x6
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c967 h _x1 _x4 _x5 _x6 _x12 t _x17 h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c969 h _x1 _x4 _x5 _x6 t _x12 _x17 h0)
  exact c788 h h2 _x7 _x15 _x21 _x19 h1
theorem c6227 (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x4 : ¬ p false 0 4) (_x31 : ¬ p true 1 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p true 4 6 := fun t => c6218 h t _x4 h1 _x21 _x14 _x12 _x17 _x6 _x29
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c6217 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h5 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c6223 h t _x36 _x40 _x4 _x31 _x21 _x14 _x12 _x17 _x6 _x29)
  have h14 : ¬ p true 1 6 := fun t => c257 h h11 h3 h13 h7 _x29 t
  have h15 : ¬ p true 2 5 := fun t => c43 h h3 h6 _x29 h10 t h13
  have h16 : ¬ p true 1 4 := fun t => c6224 h t h15 h14 h13 _x36 _x40 h2 _x31 h6 h7 h10 h11
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c462 h t h9 h12 h4 h17 h1
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c135 h h19 h3 h13 t _x29 h10
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h20)
  exact c6226 h h21 h18 _x6 h17 h12 h0 _x4 _x21 h5 _x14 _x12 _x17
theorem c6228 (_x34 : p true 2 4) (_x11 : p false 1 6) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c379 h _x27 _x26 _x38 _x29 t _x36
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c737 h _x27 _x26 _x38 t _x34 _x36
  have h3 : ¬ p true 3 6 := fun t => c163 h _x25 _x22 _x29 t _x36 _x34
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  exact c770 h _x11 h1 _x14 _x19 h4 h5
theorem c6229 (_x16 : p false 3 4) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c770 h _x11 _x7 _x14 _x19 _x16 t
  have h1 : ¬ p false 1 3 := fun t => c776 h t _x7 _x14 _x21 _x20 _x16
  exact c969 h _x1 _x4 _x5 _x6 h1 _x12 _x17 h0
theorem c6230 (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p true 1 4 := fun t => c253 h h2 h1 t _x29 h0 _x36
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c6217 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h6 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : ¬ p true 1 2 := fun t => c379 h h2 h9 h8 _x29 t _x36
  have h11 : ¬ p true 1 6 := fun t => c299 h h9 h7 t _x36 h0 h8
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : ¬ p true 2 4 := fun t => c6228 h t h13 h9 _x36 _x19 h1 h7 _x14 h8 h2 _x29
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c6229 h t h13 h12 _x5 _x19 _x4 h5 _x21 h6 _x14 _x12 _x17 _x6
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c967 h h6 _x4 _x5 _x6 _x12 h16 _x17 t)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c971 h h6 _x4 _x5 _x6 t _x12 h16 _x17)
  exact c824 h h4 h18 h17 _x21 _x14 h15
theorem c6231 (_x40 : ¬ p true 4 5) (_x4 : ¬ p false 0 4) (_x31 : ¬ p true 1 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : ¬ p true 4 6 := fun t => c6218 h t _x4 h0 _x21 _x14 _x12 _x17 _x6 _x29
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c6217 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h4 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c6227 h t _x40 _x4 _x31 _x21 _x14 _x12 _x17 _x6 _x29)
  have h13 : ¬ p true 1 4 := fun t => c253 h h10 h2 t _x29 h6 h12
  have h14 : ¬ p true 2 5 := fun t => c279 h h10 h5 _x29 h9 t h12
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c6230 h t h12 h11 _x4 _x21 _x14 _x12 _x17 _x6 _x29)
  have h17 : ¬ p false 2 6 := fun t => c462 h h16 h8 t h3 h15 h0
  have h18 : ¬ p false 1 2 := fun t => c432 h h16 h8 t h15 h3 _x21
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c7 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c263 h h10 h5 h19 h6 h9 t
  have h21 : ¬ p true 3 4 := fun t => c259 h h10 h2 t _x29 h19 h12
  have h22 : ¬ p true 0 5 := fun t => c379 h h10 t h9 _x29 h19 h12
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c1790 h h13 t h21 h1 h22 _x31 h14 h20)
  have h25 : ¬ p false 0 3 := fun t => c656 h t h8 _x14 _x21 h3 h23
  have h26 : ¬ p true 1 6 := fun t => c257 h h10 h2 h24 h6 _x29 t
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c930 h h4 h25 _x4 _x6 h18 _x12 t h17)
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h26)
  exact c448 h h16 h8 h27 h3 h28 h0
theorem c6232 (_x5 : p false 0 5) (_x11 : p false 1 6) (_x40 : p true 4 5) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 2 6 := fun t => c725 h _x27 h1 _x40 h2 h0 t
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p true 1 2 := fun t => c25 h h1 _x22 t h0 h2 _x40
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c462 h _x5 _x2 h4 _x20 t _x10
  have h8 : ¬ p false 4 5 := fun t => c438 h _x5 _x2 h6 _x11 _x20 t
  have h9 : ¬ p false 2 4 := fun t => c448 h _x5 _x2 t _x20 _x11 _x10
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h11 : ¬ p true 3 6 := fun t => c519 h _x27 _x22 h10 _x40 h2 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c332 h t _x2 _x14 _x10 _x11 h12
  have h14 : ¬ p false 1 3 := fun t => c312 h _x5 _x2 h6 t h12 _x21
  exact c1636 h h13 h14 _x12 _x17 _x4 h7 h9 h8
theorem c6233 (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c605 h _x27 _x25 _x40 _x38 _x29 t
  have h1 : ¬ p true 5 6 := fun t => c587 h _x27 _x25 _x30 _x29 _x38 t
  have h2 : ¬ p true 3 6 := fun t => c519 h _x27 _x22 _x30 _x40 _x38 t
  exact c1597 h _x23 _x28 _x34 _x35 h0 h2 _x41 h1
theorem c6234 (_x39 : ¬ p true 3 6) (_x9 : p false 1 4) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c1597 h _x23 _x28 _x34 _x35 _x32 _x39 _x41 t)
  have h3 : ¬ p false 3 4 := fun t => c774 h _x9 h0 _x14 _x21 h1 t
  have h4 : ¬ p true 3 4 := fun t => c503 h _x27 _x22 _x29 t _x40 h2
  exact c16 h h3 h4
theorem c6235 (_x18 : p false 3 6) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c774 h _x9 _x7 _x14 _x21 _x18 t
  have h1 : ¬ p false 1 3 := fun t => c824 h _x9 t _x18 _x21 _x14 _x13
  exact c971 h _x1 _x4 _x5 _x6 h1 _x12 h0 _x17
theorem c6236 (_x4 : ¬ p false 0 4) (_x31 : ¬ p true 1 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c6217 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h2 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h10 : ¬ p true 4 6 := fun t => c6218 h t _x4 h0 _x21 _x14 _x12 _x17 _x6 _x29
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c6231 h t _x4 _x31 _x21 _x14 _x12 _x17 _x6 _x29)
  have h12 : ¬ p true 1 2 := fun t => c25 h h9 h3 t h4 h7 h11
  have h13 : ¬ p true 2 6 := fun t => c725 h h8 h9 h11 h7 h4 t
  have h14 : ¬ p true 1 6 := fun t => c605 h h8 h9 h11 h7 _x29 t
  have h15 : ¬ p true 2 5 := fun t => c37 h h9 h3 _x29 h4 t h11
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h19 : ¬ p false 0 5 := fun t => c6232 h t h18 h11 _x4 h0 h1 _x21 h3 _x14 _x12 h6 _x17 h8
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 2 4 := fun t => c35 h h20 h3 _x29 h4 t h11
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h23 : ¬ p true 1 4 := fun t => c6233 h t h21 h15 h12 h11 h10 h9 h3 h5 h7 h8 _x29
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  have h25 : ¬ p false 3 6 := fun t => c6235 h t h24 h22 h19 h16 _x4 _x21 h2 _x14 _x12 _x17 _x6
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c967 h h2 _x4 h19 _x6 _x12 t _x17 h25)
  have h27 : p false 1 3 := Classical.byContradiction (fun t => c969 h h2 _x4 h19 _x6 t _x12 _x17 h25)
  exact c808 h h0 h27 h26 h1 h17 _x14
theorem c6237 (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x40 : p true 4 5) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 _x38 _x40 t
  have h1 : ¬ p true 1 4 := fun t => c845 h _x32 t _x40 _x38 _x33 _x36
  have h2 : ¬ p true 2 5 := fun t => c279 h _x27 _x22 _x29 _x38 t _x36
  have h3 : ¬ p true 2 4 := fun t => c815 h _x32 _x29 _x38 _x40 t _x36
  have h4 : ¬ p true 3 4 := fun t => c5277 h _x22 _x26 h0 _x42 _x27 _x31 _x25 _x36 t h1 _x29 _x38
  exact c1810 h _x25 h1 h3 h4 _x26 _x31 h2 _x42
theorem c6238 (_x40 : p true 4 5) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x31 : ¬ p true 1 5) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c381 h _x27 t _x38 _x33 _x28 _x32
  have h1 : ¬ p true 5 6 := fun t => c263 h _x27 _x22 _x28 _x33 _x38 t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 _x38 _x40 t
  have h5 : ¬ p true 0 4 := fun t => c25 h t _x22 _x28 _x33 _x38 _x40
  have h6 : ¬ p true 2 6 := fun t => c6237 h t h5 _x40 h0 h1 _x32 _x31 _x22 _x33 _x38 _x27 _x29
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c464 h _x4 h3 h7 _x21 h2 t
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c519 h _x27 _x22 h9 _x40 _x38 t
  have h11 : ¬ p true 0 3 := fun t => c575 h _x27 t _x38 _x40 h9 _x32
  exact c1137 h _x23 h11 h5 h0 h6 h10 h4 h1
theorem c6239 (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c700 h _x4 t _x18 _x15 _x14 _x19
  have h1 : ¬ p false 3 4 := fun t => c654 h _x4 _x2 _x14 _x21 _x18 t
  exact c1231 h _x1 _x7 _x9 _x11 h0 _x12 h1 _x17
theorem c6240 (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c6239 h t _x9 _x15 _x19 _x11 _x7 _x4 _x21 _x1 _x14 _x12 _x2 _x17
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1227 h _x1 _x7 _x9 _x11 _x12 t _x17 h0)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c1229 h _x1 _x7 _x9 _x11 t _x12 _x17 h0)
  exact c668 h h2 _x2 _x15 _x21 _x19 h1
theorem c6241 (_x15 : p false 2 6) (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c464 h _x4 _x2 _x15 _x21 _x10 t
  exact c6240 h h0 _x15 _x17 _x19 _x11 _x7 _x4 _x21 _x1 _x14 _x12 _x2
theorem c6242 (_x30 : p true 1 4) (_x36 : p true 2 6) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c279 h _x27 _x22 _x29 _x38 t _x36
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 3 4 := fun t => c171 h _x27 _x22 _x30 t _x33 _x36
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c656 h t h1 _x14 _x21 _x20 h3
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c6211 h _x30 h5 t _x22 _x33 _x23 _x38 _x27 _x29
  have h7 : ¬ p true 2 4 := fun t => c239 h _x27 h5 _x33 t _x30 _x32
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c1795 h t h7 h2 h6 _x26 _x31 h0 _x42)
  exact c253 h _x27 h8 _x30 _x29 _x33 _x36
theorem c6243 (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c257 h _x27 _x25 t _x33 _x29 _x32
  have h1 : ¬ p true 3 4 := fun t => c261 h _x27 _x25 t _x33 _x28 _x32
  have h2 : ¬ p true 4 6 := fun t => c157 h _x25 _x22 _x29 _x33 _x36 t
  exact c1790 h _x30 h0 h1 h2 _x26 _x31 _x35 _x42
theorem c6244 (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c279 h _x27 _x22 _x29 _x38 t _x36
  have h1 : ¬ p true 3 4 := fun t => c5277 h _x22 _x26 _x41 _x42 _x27 _x31 _x25 _x36 t _x30 _x29 _x38
  exact c1800 h _x25 _x30 h1 _x41 _x26 _x31 h0 _x42
theorem c6245 (_x31 : ¬ p true 1 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c6217 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h1 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c6236 h t _x31 _x21 _x14 _x12 _x17 _x6 _x29)
  have h10 : ¬ p false 1 2 := fun t => c436 h h9 h5 t h8 _x21 h0
  have h11 : ¬ p false 1 6 := fun t => c452 h h9 h5 _x14 h8 t h0
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : ¬ p true 5 6 := fun t => c263 h h7 h2 h12 h3 h6 t
  have h15 : ¬ p true 0 5 := fun t => c381 h h7 t h6 h3 h12 h13
  have h16 : ¬ p true 4 5 := fun t => c6238 h t h13 h12 h9 _x31 _x21 h2 h3 h4 h6 h7 _x29
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 2 6 := fun t => c6241 h t h17 h11 h10 h9 h8 _x21 h1 _x14 _x12 h5 _x17
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c279 h h7 h2 _x29 h6 t h19
  have h21 : ¬ p true 1 4 := fun t => c6242 h t h19 h15 h14 h13 _x31 h0 _x21 h2 _x14 h3 h4 h6 h7 _x29
  have h22 : ¬ p true 0 4 := fun t => c6243 h t h21 h20 h19 h15 h14 h13 h12 _x31 h2 h3 h7 _x29
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c6244 h t h22 h21 h19 h15 h14 _x31 h2 h6 h7 _x29)
  have h24 : ¬ p true 2 4 := fun t => c155 h h7 h2 _x29 h3 t h23
  have h25 : ¬ p true 3 4 := fun t => c143 h h7 h2 h12 h3 t h23
  exact c1810 h h22 h21 h24 h25 h15 _x31 h20 h14
theorem c6246 (_x41 : p true 4 6) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 4 5 := fun t => c507 h _x27 h0 _x29 h2 t _x41
  have h4 : ¬ p true 3 4 := fun t => c143 h _x27 h0 _x28 h1 t _x41
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h7 : ¬ p false 0 3 := fun t => c668 h t _x2 _x15 _x21 h5 h6
  have h8 : ¬ p false 3 6 := fun t => c654 h _x4 _x2 _x14 _x21 t h6
  exact c1224 h _x1 _x7 _x10 _x11 h7 _x12 _x17 h8
theorem c6247 (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c656 h t _x2 _x14 _x21 _x20 _x16
  have h1 : ¬ p false 3 6 := fun t => c654 h _x4 _x2 _x14 _x21 t _x16
  exact c1224 h _x1 _x7 _x10 _x11 h0 _x12 _x17 h1
theorem c6248 (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x9 : p false 1 4) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 2 6 := fun t => c291 h _x27 h1 _x31 h2 h3 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c381 h _x27 t h2 h3 _x28 _x32
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c462 h h7 h0 h5 _x20 _x9 t
  have h9 : ¬ p false 1 2 := fun t => c432 h h7 h0 t _x9 _x20 _x21
  have h10 : ¬ p true 5 6 := fun t => c263 h _x27 h1 _x28 h3 h2 t
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p false 1 6 := fun t => c456 h h11 h0 _x14 _x21 t _x9
  have h13 : ¬ p true 4 6 := fun t => c6246 h t h12 h11 h8 h9 _x28 h5 _x21 _x1 _x14 _x12 h0 _x17 _x27 _x29
  have h14 : ¬ p false 3 4 := fun t => c6247 h t h12 h11 h8 h9 _x20 _x21 _x1 _x14 _x12 h0 _x17
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c1226 h _x1 h9 h8 h12 t _x12 h14 _x17)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c1222 h _x1 h9 h8 h12 _x12 h14 _x17 t)
  have h18 : ¬ p false 4 5 := fun t => c700 h h11 h16 h17 h5 _x14 t
  have h19 : ¬ p false 2 4 := fun t => c704 h h11 h16 h17 _x21 _x14 t
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : ¬ p true 0 3 := fun t => c567 h _x27 t h15 h20 _x31 _x32
  have h23 : ¬ p true 3 6 := fun t => c859 h _x32 _x31 h20 h21 h3 t
  exact c1137 h _x23 h22 _x25 h6 h4 h23 h13 h10
theorem c6249 (_x32 : p true 1 6) (_x28 : p true 1 2) (_x9 : p false 1 4) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 2 6 := fun t => c291 h _x27 h0 _x31 h1 h2 t
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p true 0 5 := fun t => c381 h _x27 t h1 h2 _x28 _x32
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 2 := fun t => c432 h h7 h5 t _x9 _x20 _x21
  have h9 : ¬ p false 1 5 := fun t => c462 h h7 h5 h4 _x20 _x9 t
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c6248 h t _x32 _x28 _x9 _x31 _x20 _x21 _x1 _x14 _x12 _x23 _x17 _x27 _x29)
  have h11 : ¬ p true 2 4 := fun t => c63 h h10 h0 _x31 h1 h2 t
  have h12 : ¬ p true 4 5 := fun t => c25 h h10 h0 _x28 h2 h1 t
  have h13 : ¬ p true 3 4 := fun t => c261 h _x27 h10 t h2 _x28 _x32
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h17 : ¬ p false 1 6 := fun t => c444 h h7 h5 h14 _x9 t _x21
  have h18 : ¬ p false 0 3 := fun t => c668 h t h5 h4 _x21 h15 h16
  have h19 : ¬ p false 3 6 := fun t => c658 h h7 h5 h4 t h16 h15
  exact c1224 h _x1 h8 h9 h17 h18 _x12 _x17 h19
theorem c6250 (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 2 6 := fun t => c291 h _x27 h1 _x31 h2 h3 t
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p true 5 6 := fun t => c263 h _x27 h1 _x28 h3 h2 t
  have h7 : ¬ p true 1 6 := fun t => c6249 h t _x28 h0 _x31 _x20 _x21 _x1 _x14 _x12 _x23 _x17 _x27 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c456 h t h5 _x14 _x21 h8 h0
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c63 h h10 h1 _x31 h2 h3 t
  have h12 : ¬ p true 4 5 := fun t => c25 h h10 h1 _x28 h3 h2 t
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : ¬ p false 0 5 := fun t => c444 h t h5 h13 h0 h8 _x21
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c141 h h15 h10 t h3 _x28 _x31
  have h17 : ¬ p true 3 6 := fun t => c371 h _x27 h15 _x31 _x28 h3 t
  exact c1837 h _x30 h11 h16 h12 h7 h4 h17 h6
theorem c6251 (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 6 := fun t => c291 h _x27 _x22 _x31 _x38 _x33 t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 3 6 := fun t => c774 h h1 h0 _x14 _x21 t h3
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c603 h _x27 _x25 t _x31 _x29 h5
  have h7 : ¬ p true 4 6 := fun t => c529 h _x25 _x22 _x31 _x38 h5 t
  have h8 : ¬ p true 2 5 := fun t => c287 h _x27 _x22 _x31 t _x33 h5
  exact c1497 h _x23 _x28 h8 h2 _x30 _x37 h6 h7
theorem c6252 (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c6217 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c6245 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h7 : ¬ p true 1 2 := fun t => c6250 h t _x30 h6 h2 _x21 h5 _x14 _x12 h0 _x17 h4 _x29
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c432 h t h1 h8 h3 h2 _x21
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h13 : ¬ p true 2 6 := fun t => c291 h h4 h10 h6 h11 h12 t
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p true 2 4 := fun t => c63 h _x25 h10 h6 h11 h12 t
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c6251 h t _x25 h7 _x30 h6 _x21 h10 _x14 h12 h0 h11 h4 _x29)
  have h17 : ¬ p true 4 6 := fun t => c527 h h4 h10 h6 h11 h16 t
  have h18 : ¬ p true 2 5 := fun t => c59 h _x25 h10 h6 t h12 h16
  have h19 : ¬ p true 5 6 := fun t => c595 h h4 _x25 h16 _x29 h6 t
  have h20 : ¬ p true 1 6 := fun t => c599 h h4 _x25 h16 h11 h6 t
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c1597 h h0 h7 h15 h18 h20 t h17 h19)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : ¬ p true 4 5 := fun t => c603 h h4 _x25 t h6 _x29 h21
  have h24 : ¬ p false 0 4 := fun t => c456 h t h1 _x14 _x21 h22 h3
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  exact c6226 h h8 h9 _x6 h3 h14 h25 h24 _x21 h5 _x14 _x12 _x17
theorem c6253 (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c6245 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h6 : ¬ p true 2 6 := fun t => c291 h h3 h1 h5 h2 h4 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c6217 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h8 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h11 : ¬ p true 1 2 := fun t => c6250 h t _x30 h5 h7 _x21 h0 _x14 _x12 h8 _x17 h3 _x29
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c432 h t h9 h12 h10 h7 _x21
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c6252 h t _x30 _x21 _x14 _x12 _x17 _x6 _x29
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c456 h h16 h9 _x14 _x21 t h10
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c377 h h3 h14 t h4 _x29 h18
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c6153 h _x30 t h15 h6 h14 h19 h11 h5 h8 h3 _x29)
  have h21 : ¬ p true 4 6 := fun t => c507 h h3 h1 _x29 h2 h20 t
  have h22 : ¬ p true 3 4 := fun t => c621 h h3 h14 h20 t _x29 h18
  exact c1500 h h8 h11 h19 h6 h15 _x30 h22 h21
theorem c6254 (_x9 : p false 1 4) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p false 1 6 := fun t => c456 h _x4 h0 _x14 _x21 t _x9
  have h2 : ¬ p true 1 6 := fun t => c6249 h t _x28 _x9 _x31 _x20 _x21 _x1 _x14 _x12 _x23 _x17 _x27 _x29
  exact c11 h h1 h2
theorem c6255 (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c6240 h _x9 _x15 _x17 _x19 _x11 t _x4 _x21 _x1 _x14 _x12 _x2)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1219 h _x1 _x9 t _x11 _x3 _x12 _x17 _x18)
  exact c436 h _x4 _x2 h0 h1 _x21 _x20
theorem c6256 (_x9 : ¬ p false 1 4) (_x19 : p false 4 5) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c6255 h t _x9 _x19 _x18 _x3 _x4 _x15 _x20 _x21 _x1 _x14 _x12 _x2 _x17)
  have h1 : ¬ p false 1 2 := fun t => c440 h _x4 _x2 t h0 _x21 _x19
  have h2 : ¬ p false 1 5 := fun t => c452 h _x4 _x2 _x14 t h0 _x20
  exact c1234 h _x1 h1 _x9 h2 _x3 _x12 _x17 _x18
theorem c6257 (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 2 6 := fun t => c291 h _x27 h1 _x31 h2 h3 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p false 0 3 := fun t => c656 h t h6 _x14 _x21 _x20 h7
  have h9 : ¬ p false 3 6 := fun t => c654 h h0 h6 _x14 _x21 t h7
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : ¬ p true 4 6 := fun t => c6211 h _x30 h10 t h1 h3 _x23 h2 _x27 _x29
  have h13 : ¬ p true 4 5 := fun t => c519 h _x27 h1 _x30 t h2 h11
  have h14 : ¬ p true 2 5 := fun t => c287 h _x27 h1 _x31 t h3 h11
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c1498 h _x23 t h14 h4 _x25 _x37 h13 h12)
  have h17 : ¬ p false 1 4 := fun t => c6254 h t h16 h0 _x31 _x20 _x21 _x1 _x14 _x12 _x23 _x17 _x27 _x29
  exact c6256 h h17 h15 _x17 h9 h8 h0 h5 _x20 _x21 _x1 _x14 _x12 h6
theorem c6258 (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c440 h _x4 _x2 t _x11 _x21 _x19
  have h1 : ¬ p false 1 5 := fun t => c452 h _x4 _x2 _x14 t _x11 _x20
  exact c1232 h _x1 h0 _x9 h1 _x12 _x16 _x17 _x18
theorem c6259 (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x17 : ¬ p false 3 5) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c6256 h _x9 _x19 _x17 _x18 t _x4 _x15 _x20 _x21 _x1 _x14 _x12 _x2)
  have h1 : ¬ p false 3 4 := fun t => c656 h h0 _x2 _x14 _x21 _x20 t
  have h2 : ¬ p false 1 6 := fun t => c6258 h t h1 _x18 _x19 _x9 _x4 _x20 _x21 _x1 _x14 _x12 _x2 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c6240 h _x9 _x15 _x17 _x19 h2 t _x4 _x21 _x1 _x14 _x12 _x2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c1217 h _x1 _x9 t h2 _x12 h1 _x17 _x18)
  exact c436 h _x4 _x2 h3 h4 _x21 _x20
theorem c6260 (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c6259 h t _x19 _x17 _x9 _x2 _x4 _x15 _x20 _x21 _x1 _x14 _x12)
  have h1 : ¬ p false 3 4 := fun t => c654 h _x4 _x2 _x14 _x21 h0 t
  have h2 : ¬ p false 0 3 := fun t => c700 h _x4 t h0 _x15 _x14 _x19
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c6240 h _x9 _x15 _x17 _x19 _x11 t _x4 _x21 _x1 _x14 _x12 _x2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c1221 h _x1 _x9 t _x11 h2 _x12 h1 _x17)
  exact c436 h _x4 _x2 h3 h4 _x21 _x20
theorem c6261 (_x19 : p false 4 5) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c6259 h t _x19 _x17 _x9 _x2 _x4 _x15 _x20 _x21 _x1 _x14 _x12)
  have h1 : ¬ p false 0 3 := fun t => c700 h _x4 t h0 _x15 _x14 _x19
  have h2 : ¬ p false 3 4 := fun t => c654 h _x4 _x2 _x14 _x21 h0 t
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c6260 h t _x19 _x9 _x4 _x15 _x20 _x21 _x1 _x14 _x12 _x2 _x17)
  have h4 : ¬ p false 1 2 := fun t => c440 h _x4 _x2 t h3 _x21 _x19
  have h5 : ¬ p false 1 5 := fun t => c452 h _x4 _x2 _x14 t h3 _x20
  exact c1236 h _x1 h4 _x9 h5 h1 _x12 h2 _x17
theorem c6262 (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 2 6 := fun t => c291 h _x27 h1 _x31 h2 h3 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c6261 h t _x9 _x17 _x12 h0 _x4 h5 _x20 _x21 _x1 _x14
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c519 h _x27 h1 _x30 h7 h2 t
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c654 h _x4 h0 _x14 _x21 h9 t
  have h11 : ¬ p true 5 6 := fun t => c515 h _x27 h1 _x30 _x37 h2 t
  have h12 : ¬ p true 4 6 := fun t => c527 h _x27 h1 _x31 h2 _x37 t
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : ¬ p true 1 6 := fun t => c575 h _x27 h13 h2 h7 _x30 t
  have h15 : ¬ p true 2 5 := fun t => c55 h h13 h1 _x30 h7 t h3
  have h16 : ¬ p true 2 4 := fun t => c67 h h13 h1 _x31 h7 t h3
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c1597 h _x23 t h16 h15 h14 h8 h12 h11)
  have h20 : ¬ p false 1 5 := fun t => c452 h _x4 h0 _x14 t h17 _x20
  have h21 : ¬ p true 0 5 := fun t => c23 h t h1 h19 h3 _x37 h7
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c1236 h _x1 t _x9 h20 _x3 _x12 h10 _x17)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  exact c476 h h23 _x4 h18 h22 h17 _x21
theorem c6263 (_x9 : ¬ p false 1 4) (_x25 : ¬ p true 0 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c6257 h t _x25 _x30 _x31 _x20 _x21 _x1 _x14 _x12 _x23 _x17 _x27 _x29)
  have h3 : ¬ p true 5 6 := fun t => c515 h _x27 h1 _x30 h2 h0 t
  have h4 : ¬ p true 4 6 := fun t => c527 h _x27 h1 _x31 h0 h2 t
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 2 6 := fun t => c291 h _x27 h1 _x31 h0 h6 t
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : ¬ p false 4 5 := fun t => c6261 h t _x9 _x17 _x12 h9 h5 h8 _x20 _x21 _x1 _x14
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c519 h _x27 h1 _x30 h11 h0 t
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c6262 h t _x9 h2 h5 _x30 _x31 _x20 _x21 _x1 _x14 _x12 _x23 _x17 _x27)
  have h15 : ¬ p false 2 4 := fun t => c704 h h5 h14 h13 _x21 _x14 t
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c67 h t h1 _x31 h11 h16 h6
  have h18 : ¬ p true 0 5 := fun t => c35 h t h1 _x29 h6 h16 h11
  exact c1137 h _x23 h17 _x25 h18 h7 h12 h4 h3
theorem c6264 (_x25 : ¬ p true 0 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c6257 h t _x25 _x30 _x31 _x20 _x21 _x1 _x14 _x12 _x23 _x17 _x27 _x29)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c6263 h t _x25 _x30 _x31 _x20 _x21 _x1 _x14 _x12 _x23 _x17 _x27 _x29)
  have h5 : ¬ p false 1 6 := fun t => c456 h h2 h0 _x14 _x21 t h4
  have h6 : ¬ p true 1 2 := fun t => c6254 h h4 t h2 _x31 _x20 _x21 _x1 _x14 _x12 _x23 _x17 _x27 _x29
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h9 : ¬ p true 0 5 := fun t => c617 h _x27 t h1 h3 _x30 h7
  have h10 : ¬ p false 0 5 := fun t => c432 h t h0 h8 h4 _x20 _x21
  exact c5 h h10 h9
theorem c6266 (_x37 : p true 3 4) (_x9 : p false 1 4) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c63 h _x25 _x22 _x31 _x38 _x33 t
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c591 h _x27 _x25 _x30 _x31 _x38 t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p true 4 6 := fun t => c527 h _x27 _x22 _x31 _x38 _x37 t
  have h5 : ¬ p true 2 5 := fun t => c59 h _x25 _x22 _x31 t _x33 _x37
  have h6 : ¬ p true 1 6 := fun t => c599 h _x27 _x25 _x37 _x38 _x31 t
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c1597 h _x23 t h0 h5 h6 h2 h4 _x42)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : ¬ p true 0 5 := fun t => c131 h t _x25 _x30 h7 _x33 _x38
  have h10 : ¬ p false 0 5 := fun t => c444 h t h3 h1 _x9 h8 _x21
  exact c5 h h10 h9
theorem c6267 (_x9 : p false 1 4) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c591 h _x27 _x25 _x30 _x31 _x38 t
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c63 h _x25 _x22 _x31 _x38 _x33 t
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p true 3 4 := fun t => c6266 h t _x9 _x42 _x25 _x30 _x31 _x21 _x22 _x33 _x23 _x38 _x27
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 1 2 := fun t => c774 h _x9 t _x14 _x21 h1 h6
  have h8 : ¬ p false 0 5 := fun t => c636 h t h4 h3 h6 h1 _x21
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  exact c131 h h10 _x25 _x30 h9 _x33 _x38
theorem c6268 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c6245 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c6253 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c6217 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c6264 h t h7 h6 h8 _x21 h4 _x14 _x12 h2 _x17 h0 _x29)
  have h10 : ¬ p true 5 6 := fun t => c587 h h0 h9 h7 _x29 h1 t
  have h11 : ¬ p false 1 4 := fun t => c6267 h t h10 h9 h7 h6 _x21 h5 _x14 h3 h2 h1 h0
  have h12 : ¬ p true 3 6 := fun t => c591 h h0 h9 h7 h6 h1 t
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p true 2 4 := fun t => c63 h h9 h5 h6 h1 h3 t
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p true 2 6 := fun t => c291 h h0 h5 h6 h1 h3 t
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h19 : ¬ p false 0 3 := fun t => c656 h t h18 _x14 _x21 h8 _x16
  have h20 : ¬ p false 0 4 := fun t => c654 h t h18 _x14 _x21 h13 _x16
  have h21 : ¬ p false 0 5 := fun t => c636 h t h18 h15 _x16 h13 _x21
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h24 : ¬ p true 4 6 := fun t => c6211 h h7 h22 t h5 h3 h2 h1 h0 _x29
  have h25 : ¬ p true 2 5 := fun t => c121 h h9 h22 h3 t h6 h7
  have h26 : ¬ p true 1 2 := fun t => c131 h h23 h9 h7 t h3 h1
  have h27 : ¬ p true 4 5 := fun t => c6233 h h7 h14 h25 h26 t h24 h9 h5 h2 h1 h0 _x29
  have h28 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h26)
  have h29 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h27)
  have h30 : ¬ p false 1 3 := fun t => c760 h t h28 h15 h29 _x21 h13
  have h31 : ¬ p false 1 6 := fun t => c6229 h _x16 t h28 h21 h29 h20 h8 _x21 h4 _x14 _x12 _x17 _x6
  have h32 : ¬ p false 1 5 := fun t => c756 h t h28 h15 _x16 h13 _x21
  exact c5630 h h21 _x6 h11 h32 h30 h31 _x21 h20 _x16 h29 h17
theorem c6269 (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c6217 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c6245 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c6253 h t _x21 _x14 _x12 _x17 _x6 _x29)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c6264 h t h9 h8 h7 _x21 h0 _x14 _x12 h3 _x17 h6 _x29)
  have h11 : ¬ p true 2 4 := fun t => c63 h h10 h1 h8 h5 h2 t
  have h12 : ¬ p true 3 6 := fun t => c591 h h6 h10 h9 h8 h5 t
  have h13 : ¬ p true 5 6 := fun t => c587 h h6 h10 h9 _x29 h5 t
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h16 : ¬ p false 1 4 := fun t => c6267 h t h13 h10 h9 h8 _x21 h1 _x14 h2 h3 h5 h6
  have h17 : ¬ p false 3 4 := fun t => c6268 h t _x21 _x14 _x12 _x17 _x6 _x29
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 4 6 := fun t => c527 h h6 h1 h8 h5 h18 t
  have h20 : ¬ p true 2 5 := fun t => c59 h h10 h1 h8 t h2 h18
  have h21 : ¬ p true 1 6 := fun t => c599 h h6 h10 h18 h5 h8 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c1597 h h3 t h11 h20 h21 h12 h19 h13)
  have h24 : ¬ p true 0 5 := fun t => c131 h t h10 h9 h23 h2 h5
  have h25 : ¬ p true 4 5 := fun t => c25 h h10 h1 h23 h2 h5 t
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h27 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h25)
  have h28 : ¬ p false 1 2 := fun t => c438 h h26 h4 t h22 h7 h27
  have h29 : ¬ p false 0 3 := fun t => c702 h h26 t h15 h7 h14 _x14
  have h30 : ¬ p false 1 5 := fun t => c448 h h26 h4 h14 h7 h22 t
  exact c1236 h h0 h28 h16 h30 h29 _x12 h17 _x17
theorem c6270 (_x31 : p true 1 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 2 4 := fun t => c707 h h1 _x25 t _x33 h2 h0
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 1 4 := fun t => c587 h h1 _x25 t _x29 h2 h0
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 4 6 := fun t => c509 h _x25 h7 _x29 h2 h0 t
  have h9 : ¬ p true 1 2 := fun t => c263 h h1 h7 t _x33 h2 h0
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p true 2 5 := fun t => c275 h h1 h7 _x29 _x33 t h0
  have h12 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p true 2 6 := fun t => c291 h h1 h7 _x31 h2 _x33 t
  have h15 : ¬ p true 3 4 := fun t => c595 h h1 _x25 t _x29 _x31 h0
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c1497 h h12 h9 h11 h14 h5 h15 t h8)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h18 : ¬ p true 1 6 := fun t => c605 h h1 _x25 h16 h2 _x29 t
  have h19 : ¬ p true 3 6 := fun t => c603 h h1 _x25 h16 _x31 _x29 t
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : ¬ p false 0 3 := fun t => c212 h t h13 h4 h6 h20 h21
  have h23 : ¬ p false 1 5 := fun t => c852 h h20 t _x14 h4 h17 h21
  have h24 : ¬ p false 4 5 := fun t => c770 h h20 h10 _x14 t h17 h21
  have h25 : ¬ p false 0 4 := fun t => c198 h t h13 h10 h20 h21 h17
  exact c1068 h _x1 h22 h25 _x6 h23 _x17 h24 _x21
theorem c6271 (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x16 : p false 3 4) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c840 h _x10 _x9 _x16 _x18 t _x14
  have h1 : ¬ p false 1 3 := fun t => c822 h _x10 t _x18 _x20 _x13 _x14
  have h2 : ¬ p false 1 6 := fun t => c852 h t _x10 _x14 _x13 _x16 _x18
  exact c1730 h _x3 h1 _x12 _x17 _x6 h2 h0 _x21
theorem c6272 (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h2 : ¬ p false 5 6 := fun t => c6269 h t _x14 _x12 _x17 _x6 _x29
  have h3 : ¬ p true 1 5 := fun t => c6270 h t _x25 h2 h1 _x14 h0 _x17 _x6 _x29
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 4 6 := fun t => c509 h _x25 h5 _x29 h7 h6 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p true 2 4 := fun t => c707 h h10 _x25 t h0 h7 h6
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p true 1 4 := fun t => c587 h h10 _x25 t _x29 h7 h6
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p true 1 2 := fun t => c263 h h10 h5 t h0 h7 h6
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h17 : ¬ p true 2 5 := fun t => c275 h h10 h5 _x29 h0 t h6
  have h18 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h21 : ¬ p false 0 3 := fun t => c100 h t h19 _x14 h4 h14 h20
  have h22 : ¬ p false 3 6 := fun t => c6271 h t h21 h20 h4 h9 h12 h14 h2 _x14 _x12 _x17 _x6
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p true 4 5 := fun t => c513 h _x25 h5 _x29 h23 h6 t
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h24)
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c1497 h h18 h15 h17 t h13 _x37 h24 h8)
  have h27 : ¬ p true 0 5 := fun t => c277 h t h5 _x29 h0 h26 h6
  have h28 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h27)
  have h29 : ¬ p false 1 6 := fun t => c438 h h28 h19 h16 t h9 h25
  have h30 : ¬ p false 2 6 := fun t => c462 h h28 h19 t h9 h14 h4
  have h31 : ¬ p false 1 3 := fun t => c70 h h28 h19 h16 t h20 h25
  exact c1730 h h21 h31 _x12 _x17 _x6 h29 h30 h2
theorem c6273 (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c969 h _x1 _x4 _x5 _x6 t _x12 _x17 _x18)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c967 h _x1 _x4 _x5 _x6 _x12 t _x17 _x18)
  exact c806 h _x11 h0 h1 _x19 _x14 _x15
theorem c6274 (_x25 : p true 0 4) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c6269 h t _x14 _x12 _x17 _x6 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 1 4 := fun t => c587 h h8 _x25 t _x29 h7 h1
  have h10 : ¬ p true 2 4 := fun t => c707 h h8 _x25 t h4 h7 h1
  have h11 : ¬ p true 4 6 := fun t => c509 h _x25 h3 _x29 h7 h1 t
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h15 : ¬ p true 1 5 := fun t => c6270 h t _x25 h0 h2 _x14 h4 _x17 _x6 _x29
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c6272 h t _x25 _x14 _x12 _x17 _x6 _x29)
  have h18 : ¬ p true 4 5 := fun t => c503 h h8 h3 _x29 h17 t h1
  have h19 : ¬ p true 1 6 := fun t => c547 h _x25 h3 t h1 h7 h17
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : ¬ p false 0 4 := fun t => c5857 h t h6 h14 _x14 h12 h21 _x25 h17 h8 _x29
  have h23 : ¬ p false 0 5 := fun t => c5863 h h6 _x25 h17 h14 h8 t h12 h13 h21 _x29
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h25 : ¬ p true 2 6 := fun t => c277 h h24 h3 _x29 h4 t h1
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h25)
  have h27 : p false 3 6 := Classical.byContradiction (fun t => c6273 h t h26 h23 h22 h21 h20 h2 _x14 _x12 _x17 _x6)
  have h28 : ¬ p false 3 4 := fun t => c840 h h16 h12 t h27 h26 _x14
  have h29 : ¬ p false 1 3 := fun t => c822 h h16 t h27 h14 h13 _x14
  exact c971 h h2 h22 h23 _x6 h29 _x12 h28 _x17
theorem c6275 (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c277 h _x26 _x22 _x29 _x33 t _x42
  have h1 : ¬ p true 4 6 := fun t => c505 h _x26 _x22 _x29 _x37 t _x42
  exact c1499 h _x23 _x28 _x35 h0 _x25 _x30 _x40 h1
theorem c6277 (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x13 : p false 2 4) (_x5 : p false 0 5) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c2066 h t _x21 _x14 _x4 _x12 _x6 _x11 _x5 _x2 _x13 _x9 _x7)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c5916 h t _x14 _x9 _x11 _x4 _x7 _x21 _x5 _x13 _x16 _x12 _x17 _x6)
  exact c462 h _x5 _x2 h1 h0 _x9 _x10
theorem c6280 (_x31 : p true 1 5) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 1 4 := fun t => c515 h _x27 _x22 t _x37 _x38 _x42
  have h1 : ¬ p true 1 2 := fun t => c263 h _x27 _x22 t _x33 _x38 _x42
  have h2 : ¬ p true 2 6 := fun t => c291 h _x27 _x22 _x31 _x38 _x33 t
  have h3 : ¬ p true 4 6 := fun t => c537 h _x24 _x22 _x31 _x42 t _x37
  exact c1499 h _x23 h1 _x35 h2 _x25 h0 _x40 h3
theorem c6281 (_x15 : p false 2 6) (_x10 : p false 1 5) (_x13 : p false 2 4) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c458 h _x5 _x2 _x15 t _x9 _x19
  have h1 : ¬ p false 4 6 := fun t => c462 h _x5 _x2 _x15 t _x9 _x10
  exact c2066 h h1 _x21 _x14 _x4 _x12 _x6 h0 _x5 _x2 _x13 _x9 _x7
theorem c6282 (_x16 : p false 3 4) (_x13 : p false 2 4) (_x5 : p false 0 5) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x21 : ¬ p false 5 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 1 2 := fun t => c263 h h2 _x22 t h3 h4 h5
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h9 : ¬ p false 1 3 := fun t => c70 h _x5 h8 h7 t _x16 h0
  have h10 : ¬ p false 0 3 := fun t => c122 h _x5 t _x16 _x9 h7 _x14
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c6280 h t h11 _x40 _x37 _x25 _x35 h5 _x22 h3 _x23 h4 h2
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c6281 h t h13 _x13 _x5 h0 _x9 h1 h7 _x21 _x14 _x12 h8 _x6
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c1728 h h10 h9 _x12 _x17 _x6 h14 t _x21)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c1730 h h10 h9 _x12 _x17 _x6 t h14 _x21)
  exact c452 h h1 h8 _x14 h13 h16 h15
theorem c6283 (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x13 : p false 2 4) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c6277 h t _x10 _x16 _x13 _x5 _x9 _x4 _x7 _x21 _x14 _x12 _x2 _x17 _x6)
  have h1 : ¬ p false 2 6 := fun t => c6281 h t _x10 _x13 _x5 _x19 _x9 _x4 _x7 _x21 _x14 _x12 _x2 _x6
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c2090 h h0 t _x13 _x12 _x16 _x17 _x5 _x9 _x7 _x4 _x14)
  have h3 : ¬ p false 4 6 := fun t => c438 h _x5 _x2 _x7 h0 t _x19
  have h4 : ¬ p false 1 3 := fun t => c104 h h2 _x2 _x14 _x19 _x9 t
  exact c1713 h h4 _x12 _x16 _x17 _x6 h1 h3 _x21
theorem c6284 (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c291 h _x27 _x22 _x31 _x38 _x33 t
  have h1 : ¬ p true 4 6 := fun t => c527 h _x27 _x22 _x31 _x38 _x37 t
  exact c1499 h _x23 _x28 _x35 h0 _x25 _x30 _x40 h1
theorem c6285 (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x28 : ¬ p true 1 2) (_x21 : ¬ p false 5 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 2 5 := fun t => c275 h h3 _x22 _x29 h4 t h5
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c1499 h _x23 _x28 h6 _x36 _x25 _x30 _x40 t)
  have h10 : ¬ p false 2 4 := fun t => c6281 h h8 _x10 t _x5 h0 _x9 h1 h2 _x21 _x14 _x12 h7 _x6
  have h11 : ¬ p true 2 4 := fun t => c155 h h3 _x22 _x29 h4 t h9
  exact c13 h h10 h11
theorem c6286 (_x37 : p true 3 4) (_x9 : p false 1 4) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c6274 h t _x14 _x12 _x17 _x6 _x29
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p false 5 6 := fun t => c6269 h t _x14 _x12 _x17 _x6 _x29
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c263 h h2 h6 t h3 h4 h8
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p true 2 5 := fun t => c275 h h2 h6 _x29 h3 t h8
  have h12 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p true 1 4 := fun t => c515 h h2 h6 t _x37 h4 h8
  have h15 : ¬ p true 4 5 := fun t => c503 h h2 h6 _x29 _x37 t h8
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p true 0 5 := fun t => c6275 h t h15 h14 _x37 h0 h11 h9 h8 h6 h3 h12 _x29
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : ¬ p true 1 5 := fun t => c6284 h t h15 h14 _x37 h0 h11 h9 h6 h3 h12 h4 h2
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c6285 h t h20 h18 h15 h14 _x9 h0 h9 h7 h6 _x14 _x12 h12 _x6 _x29)
  have h22 : ¬ p true 2 4 := fun t => c159 h h2 h6 _x29 _x37 t h21
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h24 : ¬ p false 3 4 := fun t => c6282 h t h23 h18 h15 _x37 _x9 h0 h11 h7 h6 _x14 _x12 h12 _x17 _x6
  exact c6283 h h20 h24 h23 h18 h16 _x9 h1 h10 h7 _x14 _x12 h13 _x17 _x6
theorem c6287 (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1730 h _x3 _x8 _x12 _x17 _x6 t _x15 _x21)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1728 h _x3 _x8 _x12 _x17 _x6 _x15 t _x21)
  exact c438 h _x5 _x2 _x7 h0 h1 _x19
theorem c6288 (_x5 : p false 0 5) (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c6287 h t _x5 _x8 _x3 _x19 _x7 _x21 _x12 _x2 _x17 _x6)
  have h1 : ¬ p false 1 6 := fun t => c458 h _x5 _x2 h0 t _x9 _x19
  have h2 : ¬ p false 4 6 := fun t => c462 h _x5 _x2 h0 t _x9 _x10
  exact c1729 h _x3 _x8 _x12 _x17 _x6 h1 h2 _x21
theorem c6289 (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 3 4 := fun t => c6286 h t _x9 _x14 _x12 _x17 _x6 _x29
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c6274 h t _x14 _x12 _x17 _x6 _x29
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p false 5 6 := fun t => c6269 h t _x14 _x12 _x17 _x6 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c263 h h5 h9 t h6 h7 h11
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p true 2 5 := fun t => c275 h h5 h9 _x29 h6 t h11
  have h15 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c100 h t h16 _x14 _x10 _x9 h2
  have h18 : ¬ p false 1 3 := fun t => c98 h h4 h16 _x14 _x10 t h2
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : ¬ p false 0 5 := fun t => c6288 h t h18 h17 _x10 h0 _x9 h13 h10 _x12 h16 _x17 _x6
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h22 : ¬ p true 2 6 := fun t => c277 h h21 h9 _x29 h6 t h11
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c1501 h h15 h12 h14 h22 h3 t h1 _x40)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c1498 h h15 h12 h14 h22 h3 h1 _x40 t)
  exact c525 h h19 h9 h23 h24 h11 h7
theorem c6290 (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c6286 h t _x9 _x14 _x12 _x17 _x6 _x29
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c6274 h t _x14 _x12 _x17 _x6 _x29
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c6269 h t _x14 _x12 _x17 _x6 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c263 h h3 h7 t h4 h5 h9
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : ¬ p true 2 5 := fun t => c275 h h3 h7 _x29 h4 t h9
  have h13 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h14 : ¬ p false 1 5 := fun t => c6289 h t _x40 _x9 _x14 _x12 _x17 _x6 _x29
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c291 h h3 h7 h15 h5 h4 t
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c1501 h h13 h10 h12 h16 h2 t h0 _x40)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c1498 h h13 h10 h12 h16 h2 h0 _x40 t)
  have h19 : ¬ p true 0 3 := fun t => c6211 h h17 t h18 h7 h4 h13 h5 h3 _x29
  have h20 : ¬ p true 0 5 := fun t => c615 h h3 t h5 _x29 h17 h18
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  exact c122 h h22 h21 h1 _x9 h11 _x14
theorem c6291 (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 _x38 _x40 t
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c1500 h _x23 _x28 _x35 _x36 _x25 t _x37 h0)
  have h5 : ¬ p true 3 6 := fun t => c519 h _x27 _x22 h4 _x40 _x38 t
  have h6 : ¬ p true 0 3 := fun t => c551 h _x27 t _x29 h4 _x40 _x42
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  exact c248 h h1 h8 h7 h3 h2 _x9
theorem c6292 (_x9 : p false 1 4) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c6274 h t _x14 _x12 _x17 _x6 _x29
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p false 5 6 := fun t => c6269 h t _x14 _x12 _x17 _x6 _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c275 h h2 h4 _x29 h5 t h7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 1 2 := fun t => c263 h h2 h4 t h5 h9 h7
  have h11 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p true 3 4 := fun t => c6286 h t _x9 _x14 _x12 _x17 _x6 _x29
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c6290 h t _x9 _x14 _x12 _x17 _x6 _x29)
  have h16 : ¬ p true 4 6 := fun t => c507 h h2 h4 _x29 h9 h15 t
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c6291 h t h15 h13 _x9 h0 h8 h10 h7 h4 h11 h9 h2 _x29)
  have h19 : ¬ p true 1 5 := fun t => c291 h h2 h4 t h9 h5 h18
  have h20 : ¬ p true 0 5 := fun t => c277 h t h4 _x29 h5 h18 h7
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h23 : ¬ p false 0 3 := fun t => c100 h t h12 _x14 h21 _x9 h14
  have h24 : ¬ p false 1 3 := fun t => c98 h h1 h12 _x14 h21 t h14
  have h25 : ¬ p false 1 6 := fun t => c452 h h1 h12 _x14 h21 t h17
  have h26 : ¬ p false 2 6 := fun t => c462 h h22 h12 t h17 _x9 h21
  exact c1730 h h23 h24 _x12 _x17 _x6 h25 h26 h6
theorem c6293 (_x40 : p true 4 5) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 3 4 := fun t => c515 h _x27 h1 h3 t h0 h2
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p true 1 2 := fun t => c263 h _x27 h1 t _x33 h0 h2
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : ¬ p true 4 6 := fun t => c507 h _x27 h1 _x29 h0 _x40 t
  have h9 : ¬ p true 2 6 := fun t => c801 h h3 _x29 _x33 t h2 _x40
  have h10 : ¬ p true 3 6 := fun t => c519 h _x27 h1 h3 _x40 h0 t
  have h11 : ¬ p true 0 3 := fun t => c551 h _x27 t _x29 h3 _x40 h2
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h16 : ¬ p false 0 5 := fun t => c720 h t _x4 h5 h14 h13 _x14
  have h17 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 h7 t h14 h5
  have h18 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 h7 t h14 h12
  have h19 : ¬ p false 4 5 := fun t => c652 h h15 _x2 _x14 t h12 h14
  exact c1318 h _x1 h18 _x9 h17 h16 _x17 h19 _x21
theorem c6294 (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p true 4 5 := fun t => c6293 h t _x9 h3 _x21 _x1 _x14 _x33 h2 _x17 h0 _x29
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : ¬ p true 3 4 := fun t => c515 h h0 h7 h9 t h6 h8
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p true 1 2 := fun t => c263 h h0 h7 t _x33 h6 h8
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p true 2 5 := fun t => c275 h h0 h7 _x29 _x33 t h8
  have h15 : ¬ p false 1 3 := fun t => c108 h h3 _x3 t h13 _x14 h5
  have h16 : ¬ p false 1 5 := fun t => c80 h _x3 h2 h13 t h5 h11
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c291 h h0 h7 h17 h6 _x33 t
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c1498 h h1 h12 h14 h18 _x25 h10 h4 t)
  have h21 : ¬ p false 3 6 := fun t => c700 h h3 _x3 t h19 _x14 h5
  have h22 : ¬ p true 0 5 := fun t => c615 h h0 t h6 _x29 h9 h20
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c1368 h _x1 h15 _x9 h16 _x6 h21 t _x21)
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  exact c688 h h24 _x3 h11 h23 h19 _x14
theorem c6295 (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 1 := fun t => c6205 h t _x14 _x12 _x17 _x6 _x29
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p false 5 6 := fun t => c6269 h t _x14 _x12 _x17 _x6 _x29
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c263 h h4 h6 t h0 h3 h8
  have h10 : ¬ p true 2 5 := fun t => c275 h h4 h6 _x29 h0 t h8
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h12 : ¬ p true 0 4 := fun t => c6274 h t _x14 _x12 _x17 _x6 _x29
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c6292 h t _x14 _x12 _x17 _x6 _x29
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c515 h h4 h6 h15 t h3 h8
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p true 4 5 := fun t => c6293 h t h14 h13 h7 h5 _x14 h0 h2 _x17 h4 _x29
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c6294 h t h14 h12 h7 h5 _x14 h0 _x17 _x6 _x29
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : ¬ p true 4 6 := fun t => c525 h h21 h6 h15 t h8 h3
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c1498 h h1 h9 h10 t h12 h16 h18 h22)
  have h25 : ¬ p true 1 5 := fun t => c291 h h4 h6 t h3 h0 h24
  have h26 : ¬ p true 0 5 := fun t => c277 h t h6 _x29 h0 h24 h8
  have h27 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h25)
  have h28 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h26)
  have h29 : ¬ p false 1 3 := fun t => c98 h h13 h2 _x14 h27 t h17
  have h30 : ¬ p false 2 6 := fun t => c488 h h28 h13 h23 t h11 h27
  exact c6287 h h30 h28 h29 h20 h19 h11 h7 _x12 h2 _x17 _x6
theorem c6296 (_x39 : p true 3 6) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c287 h _x27 _x22 t _x35 _x33 _x39
  have h1 : ¬ p true 1 2 := fun t => c267 h _x27 _x22 t _x35 _x38 _x39
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  exact c436 h _x4 _x2 h3 h2 _x21 _x20
theorem c6297 (_x7 : p false 1 2) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c392 h _x4 t _x7 _x15 _x21 _x19
  have h1 : ¬ p false 1 6 := fun t => c440 h _x4 _x2 _x7 t _x21 _x19
  have h2 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t _x21 _x20
  exact c1221 h h0 _x9 h2 h1 _x3 _x12 _x16 _x17
theorem c6298 (_x5 : p false 0 5) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 3 4 := fun t => c636 h _x5 _x2 _x13 t _x18 _x21
  have h3 : ¬ p false 1 2 := fun t => c6297 h t h2 _x20 _x21 _x15 _x4 _x3 _x9 _x19 _x12 _x2 _x17
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c365 h _x27 h0 h1 _x35 h4 t
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 0 1 := fun t => c428 h _x2 t h6 _x21 _x19 _x13
  have h8 : ¬ p false 1 5 := fun t => c448 h _x5 _x2 _x13 _x20 h6 t
  exact c1236 h h7 h3 _x9 h8 _x3 _x12 h2 _x17
theorem c6299 (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 2 6 := fun t => c279 h _x27 _x22 _x29 h6 _x35 t
  have h8 : ¬ p true 5 6 := fun t => c275 h _x27 _x22 _x29 h4 _x35 t
  have h9 : ¬ p true 2 4 := fun t => c49 h h1 _x22 h2 t _x35 h6
  have h10 : ¬ p true 4 6 := fun t => c6211 h h2 h1 t _x22 h4 _x23 h6 _x27 _x29
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h15 : ¬ p true 3 6 := fun t => c6296 h t h14 h12 _x22 h0 _x35 h4 h5 h6 _x27
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c6298 h t h16 h14 h13 h12 h11 h0 _x3 _x9 h3 _x35 _x12 h5 _x17 _x27
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p true 3 4 := fun t => c51 h h18 _x22 h2 t h4 _x35
  have h20 : ¬ p true 1 6 := fun t => c377 h _x27 h18 _x35 h4 _x29 t
  exact c1842 h _x25 h9 h19 _x40 h20 h7 h15 h8
theorem c6300 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x41 : ¬ p true 4 6) (_x22 : ¬ p true 0 1) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 1 2 := fun t => c392 h _x4 h0 t h2 _x21 _x19
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 _x38 _x35 h4 t
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c3648 h _x23 _x22 _x30 _x33 t _x41 _x38 h5 _x29 _x42 _x36 _x35 h4
  have h8 : ¬ p false 2 4 := fun t => c428 h h1 h0 h6 _x21 _x19 t
  exact c13 h h8 h7
theorem c6301 (_x36 : p true 2 6) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c351 h _x27 _x24 _x29 t _x35 _x36
  have h1 : ¬ p true 2 4 := fun t => c231 h _x27 _x24 _x29 _x30 t _x36
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c416 h _x2 _x1 h2 _x21 _x20 h3
theorem c6302 (_x21 : p false 5 6) (_x41 : ¬ p true 4 6) (_x22 : ¬ p true 0 1) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 2 6 := fun t => c6301 h t _x21 h0 h1 _x24 _x30 _x35 h2 _x27 _x29
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c6300 h h3 t _x21 _x41 _x22 _x4 _x24 _x30 _x19 _x35 _x33 _x23 _x38 _x27 _x29)
  have h6 : ¬ p false 1 2 := fun t => c392 h _x4 h1 t h4 _x21 _x19
  have h7 : ¬ p true 1 2 := fun t => c347 h _x27 _x24 _x29 t _x35 h5
  exact c7 h h6 h7
theorem c6303 (_x15 : p false 2 6) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 1 5 := fun t => c412 h _x2 _x1 t _x19 _x20 _x15
  have h3 : ¬ p false 0 5 := fun t => c390 h t _x1 _x7 _x15 _x20 _x19
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h5 : ¬ p true 3 4 := fun t => c563 h _x27 h1 t _x30 h4 h0
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 _x7 _x15 t h6
  have h8 : ¬ p false 1 3 := fun t => c160 h _x2 _x1 t h6 _x20 _x15
  exact c1680 h _x3 h8 _x12 h7 h3 h2 _x14 _x21
theorem c6304 (_x41 : ¬ p true 4 6) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h12 : ¬ p false 5 6 := fun t => c6302 h t _x41 _x22 h1 h2 _x30 h3 h5 h6 h7 h9 h10 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c347 h h10 h2 _x29 t h5 h13
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c6303 h t h15 h12 h11 h0 h1 _x3 _x30 h3 h4 _x12 h8 h10
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c351 h h10 h2 _x29 t h5 h17
  have h19 : ¬ p true 2 4 := fun t => c817 h _x30 _x29 h9 h13 h17 t
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c1299 h _x22 h14 h18 t _x25 h19 _x40 _x41)
  have h21 : ¬ p true 0 5 := fun t => c353 h t h2 _x29 h20 h17 h5
  have h22 : ¬ p true 3 4 := fun t => c835 h h20 _x30 t h6 h5 h13
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h25 : p false 1 3 := Classical.byContradiction (fun t => c6287 h h16 h23 t _x3 h3 h15 h12 _x12 h8 _x17 _x6)
  exact c70 h h23 h8 h15 h25 h24 h3
theorem c6305 (_x41 : p true 4 6) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c235 h _x27 _x24 _x33 t _x30 _x41
  have h1 : ¬ p true 0 5 := fun t => c615 h _x27 t _x38 _x29 _x30 _x41
  have h2 : ¬ p true 1 5 := fun t => c571 h _x27 _x24 _x38 t _x30 _x41
  have h3 : ¬ p true 2 6 := fun t => c813 h _x30 _x29 _x38 _x35 t _x41
  have h4 : ¬ p true 5 6 := fun t => c797 h _x30 _x29 _x33 _x35 t _x41
  have h5 : ¬ p true 2 4 := fun t => c691 h _x27 _x24 _x38 _x35 t _x41
  exact c1549 h _x23 h0 h5 h3 h1 h2 _x40 h4
theorem c6306 (_x22 : ¬ p true 0 1) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 4 6 := fun t => c6305 h t h6 _x30 _x40 h5 h3 h2 h1 h0 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c6304 h h7 _x22 t _x3 _x30 _x40 _x12 _x17 _x6 _x29)
  have h13 : ¬ p false 1 5 := fun t => c412 h h10 h11 t h9 h8 _x15
  have h14 : ¬ p true 1 5 := fun t => c121 h h12 h6 h3 h5 t _x30
  exact c10 h h13 h14
theorem c6307 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c6306 h t h8 _x3 h1 _x40 _x12 _x17 _x6 _x29)
  have h10 : ¬ p true 2 4 := fun t => c49 h h0 h9 h1 t h3 h6
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c6299 h h9 t _x3 _x9 _x40 h3 _x12 h5 _x17 h7 _x29)
  have h12 : ¬ p true 1 5 := fun t => c121 h h11 h0 h4 h3 t h1
  have h13 : ¬ p true 0 5 := fun t => c133 h t h11 h1 _x29 h4 h3
  have h14 : ¬ p true 1 2 := fun t => c129 h h11 h0 h6 h3 t h1
  exact c1549 h h5 h14 h10 _x36 h13 h12 _x40 _x42
theorem c6308 (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p true 4 6 := fun t => c6305 h t h7 h6 _x40 h5 h3 h2 h1 h0 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c6307 h t _x42 _x3 _x9 _x40 _x12 _x17 _x6 _x29)
  have h13 : ¬ p true 0 1 := fun t => c279 h h0 t _x29 h1 h5 h12
  have h14 : ¬ p false 0 1 := fun t => c6301 h h12 h11 h9 t h7 h6 h5 h10 h0 _x29
  exact c1 h h14 h13
theorem c6309 (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p true 4 6 := fun t => c6305 h t h7 h0 _x40 h2 h3 h4 h5 h6 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c6308 h t _x3 _x9 _x40 _x12 _x17 _x6 _x29)
  have h10 : ¬ p true 0 1 := fun t => c275 h h6 t _x29 h3 h2 h9
  have h11 : ¬ p true 0 4 := fun t => c587 h h6 t h0 _x29 h5 h9
  exact c6304 h h8 h10 h11 _x3 h0 _x40 _x12 _x17 _x6 _x29
theorem c6310 (_x1 : p false 0 1) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x3 : p false 0 3) (_x30 : p true 1 4) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 0 4 := fun t => c4880 h _x14 t _x3 _x2 _x1
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 1 5 := fun t => c121 h h2 _x24 _x33 h0 t _x30
  have h4 : ¬ p true 2 6 := fun t => c253 h _x27 h2 _x30 _x29 _x33 t
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  exact c412 h _x2 _x1 h5 _x19 _x20 h6
theorem c6311 (_x24 : p true 0 3) (_x3 : p false 0 3) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 4 6 := fun t => c6305 h t _x24 _x30 _x40 h1 _x33 _x23 _x38 _x27 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c6310 h t h4 _x24 _x3 _x30 h0 _x14 _x33 h2 _x27 _x29
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c279 h _x27 h6 _x29 _x38 h1 t
  have h8 : ¬ p true 5 6 := fun t => c275 h _x27 h6 _x29 _x33 h1 t
  have h9 : ¬ p true 2 4 := fun t => c49 h _x24 h6 _x30 t h1 _x38
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h13 : ¬ p false 3 4 := fun t => c668 h _x3 h2 h10 h11 h0 t
  have h14 : ¬ p false 3 6 := fun t => c640 h _x3 h2 h12 h0 h11 t
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 0 5 := fun t => c51 h t h6 _x30 h15 _x33 h1
  have h18 : ¬ p true 1 5 := fun t => c287 h _x27 h6 t h1 _x33 h16
  have h19 : ¬ p true 1 2 := fun t => c267 h _x27 h6 t h1 _x38 h16
  exact c1549 h _x23 h19 h9 h7 h17 h18 _x40 h8
theorem c6312 (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x20 : p false 4 6) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c1549 h _x23 _x28 t _x36 _x26 _x31 _x40 _x42)
  have h5 : ¬ p false 0 4 := fun t => c436 h t h2 h3 h0 h1 _x20
  have h6 : ¬ p true 0 4 := fun t => c43 h t _x22 _x29 _x38 _x35 h4
  exact c4 h h5 h6
theorem c6313 (_x28 : p true 1 2) (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 _x28 _x35 _x38 t
  have h1 : ¬ p true 0 4 := fun t => c31 h t _x22 _x28 _x35 _x38 _x37
  exact c1137 h _x23 _x24 h1 _x26 _x36 h0 _x41 _x42
theorem c6314 (_x41 : ¬ p true 4 6) (_x26 : ¬ p true 0 5) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c275 h _x27 _x22 _x29 _x33 _x35 t
  have h1 : ¬ p true 2 6 := fun t => c279 h _x27 _x22 _x29 _x38 _x35 t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p true 1 2 := fun t => c6313 h t _x41 _x26 _x37 h0 h1 _x22 _x24 _x35 _x23 _x38 _x27
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c6312 h h3 t h2 _x26 h0 h1 _x22 _x40 _x35 _x23 _x38 _x29)
  have h5 : ¬ p true 3 6 := fun t => c287 h _x27 _x22 h4 _x35 _x33 t
  have h6 : ¬ p true 0 4 := fun t => c59 h t _x22 h4 _x35 _x33 _x37
  exact c1137 h _x23 _x24 h6 _x26 h1 h5 _x41 h0
theorem c6315 (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 2 6 := fun t => c279 h _x27 _x22 _x29 _x38 _x35 t
  have h3 : ¬ p true 5 6 := fun t => c275 h _x27 _x22 _x29 _x33 _x35 t
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h6 : ¬ p false 3 4 := fun t => c668 h _x3 h1 h4 h5 h0 t
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c51 h t _x22 _x30 h7 _x33 _x35
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c6314 h t h8 h7 _x22 _x24 _x40 _x35 _x33 _x23 _x38 _x27 _x29)
  have h10 : ¬ p true 2 4 := fun t => c155 h _x27 _x22 _x29 _x33 t h9
  have h11 : ¬ p true 1 2 := fun t => c143 h _x27 _x22 t _x33 h7 h9
  have h12 : ¬ p true 1 5 := fun t => c527 h _x27 _x22 t _x38 h7 h9
  exact c1549 h _x23 h11 h10 h2 h8 h12 _x40 h3
theorem c6316 (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c1549 h _x23 _x28 t _x36 _x26 _x31 _x40 _x42)
  have h5 : ¬ p false 3 6 := fun t => c316 h _x3 h2 h3 h0 h1 t
  have h6 : ¬ p true 3 6 := fun t => c711 h _x27 _x25 h4 _x35 _x38 t
  exact c18 h h5 h6
theorem c6317 (_x28 : p true 1 2) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c133 h t _x25 _x30 _x29 _x33 _x35
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 2 6 := fun t => c253 h _x27 _x25 _x30 _x29 _x33 t
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c587 h _x27 _x25 _x30 _x29 _x38 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c251 h _x27 _x25 _x30 _x28 _x33 t
  have h7 : ¬ p true 1 6 := fun t => c3663 h _x38 _x41 t _x29 h5 h3 _x35 _x28 h1 _x3
  exact c1155 h _x22 _x23 _x24 h0 h7 h2 h6 h4
theorem c6318 (_x41 : p true 4 6) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c253 h _x27 _x25 _x30 _x29 _x33 t
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 5 6 := fun t => c587 h _x27 _x25 _x30 _x29 _x38 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c668 h _x3 h2 h1 h5 h3 t
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c133 h t _x25 _x30 _x29 _x33 _x35
  have h9 : ¬ p true 0 1 := fun t => c6315 h t _x24 _x3 _x30 _x40 _x35 _x33 _x23 _x38 _x27 _x29
  have h10 : ¬ p true 1 2 := fun t => c6317 h t _x41 _x25 h9 _x24 _x3 _x30 _x35 _x33 _x23 _x38 _x27 _x29
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c6316 h h10 t h8 h0 h4 _x25 _x3 _x40 _x35 _x23 _x38 _x27)
  have h12 : ¬ p true 3 6 := fun t => c849 h h11 _x30 _x41 t _x33 _x35
  have h13 : ¬ p true 1 6 := fun t => c851 h t h11 _x35 _x33 h7 _x41
  exact c1155 h h9 _x23 _x24 h8 h13 h0 h12 h4
theorem c6319 (_x9 : ¬ p false 1 4) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c6309 h t _x9 _x40 _x12 _x17 _x6 _x29)
  have h10 : ¬ p true 0 3 := fun t => c6311 h t h9 h8 _x40 h1 h3 h4 h6 h7 _x29
  have h11 : ¬ p true 0 1 := fun t => c6315 h t h10 h9 h8 _x40 h2 h3 h4 h6 h7 _x29
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c4880 h h1 t h9 h5 h12
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c587 h h7 h14 h8 _x29 h6 t
  have h16 : ¬ p true 2 6 := fun t => c253 h h7 h14 h8 _x29 h3 t
  have h17 : ¬ p true 0 5 := fun t => c133 h t h14 h8 _x29 h3 h2
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h20 : ¬ p false 3 4 := fun t => c668 h h9 h5 h19 h18 h0 t
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h22 : ¬ p true 4 6 := fun t => c6318 h t h14 h10 h9 h8 _x40 h2 h3 h4 h6 h7 _x29
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c1154 h h11 h4 h10 h17 t h16 h22 h15)
  have h24 : ¬ p true 1 5 := fun t => c599 h h7 h14 h21 h6 t h23
  have h25 : ¬ p true 2 4 := fun t => c257 h h7 h14 t h3 _x29 h23
  exact c6222 h h23 h21 h15 h8 h25 h16 _x40 h14 h24 h3 h4 h6 h7
theorem c6320 (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x9 : p false 1 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p false 0 1 := fun t => c400 h h3 t _x9 h2 h4 h1
  have h6 : ¬ p false 0 4 := fun t => c464 h t h3 h1 h4 h0 _x9
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h9 : ¬ p true 2 4 := fun t => c43 h h8 h7 _x29 _x38 _x35 t
  have h10 : ¬ p true 0 5 := fun t => c133 h t h8 _x30 _x29 _x33 _x35
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c1549 h _x23 t h9 _x36 h10 _x31 _x40 _x42)
  have h12 : ¬ p true 0 3 := fun t => c129 h h8 t _x38 _x35 h11 _x30
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  exact c6315 h h7 h12 h13 _x30 _x40 _x35 _x33 _x23 _x38 _x27 _x29
theorem c6321 (_x42 : p true 5 6) (_x15 : p false 2 6) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 0 1 := fun t => c275 h h6 t _x29 h2 h1 _x42
  have h8 : ¬ p true 0 4 := fun t => c587 h h6 t _x30 _x29 h5 _x42
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c6306 h h7 _x15 t _x30 _x40 _x12 _x17 _x6 _x29)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  exact c4880 h h0 h11 h10 h4 h9
theorem c6322 (_x3 : p false 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 0 3 := fun t => c6311 h t _x3 _x30 _x40 _x14 _x33 _x23 _x38 _x27 _x29
  exact c6315 h _x22 h1 _x3 _x30 _x40 h0 _x33 _x23 _x38 _x27 _x29
theorem c6323 (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c6319 h t _x40 _x12 _x17 _x6 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p true 5 6 := fun t => c6321 h t h9 _x30 _x40 _x12 _x17 _x6 _x29
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c6320 h h10 t _x36 _x30 h0 _x40 h3 h4 h5 h7 h8 _x29)
  have h13 : ¬ p false 0 1 := fun t => c400 h h6 t h0 h1 h11 h9
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c287 h h8 h14 h12 h3 h4 t
  have h16 : ¬ p false 0 3 := fun t => c6322 h t h14 _x30 _x40 h2 h4 h5 h7 h8 _x29
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 2 4 := fun t => c49 h h17 h14 _x30 t h3 h7
  have h19 : ¬ p true 0 4 := fun t => c121 h t h17 h4 h3 h12 _x30
  have h20 : ¬ p true 1 6 := fun t => c359 h h8 h17 h4 h3 h12 t
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c1842 h h19 h18 t _x40 h20 _x36 h15 h10)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h24 : ¬ p true 0 5 := fun t => c51 h t h14 _x30 h22 h4 h3
  have h25 : ¬ p false 0 5 := fun t => c444 h t h6 h21 h0 h23 h11
  exact c5 h h25 h24
theorem c6324 (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c6323 h t _x30 _x40 _x12 _x17 _x6 _x29)
  have h8 : ¬ p true 4 6 := fun t => c813 h _x30 _x29 h5 h1 h7 t
  have h9 : ¬ p true 0 1 := fun t => c279 h h6 t _x29 h5 h1 h7
  have h10 : ¬ p true 0 4 := fun t => c253 h h6 t _x30 _x29 h2 h7
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c6304 h h8 h9 h10 t _x30 _x40 _x12 _x17 _x6 _x29)
  exact c4880 h h0 h12 h13 h4 h11
theorem c6325 (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p true 1 5 := fun t => c351 h _x27 _x24 _x29 t _x35 _x36
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c532 h _x3 h1 h5 h2 h0 t
  have h7 : ¬ p false 5 6 := fun t => c536 h _x3 h1 h5 t h0 _x16
  have h8 : ¬ p false 1 2 := fun t => c80 h _x3 h3 t h5 h2 _x16
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h12 : ¬ p true 2 4 := fun t => c705 h _x25 _x24 h9 h10 _x35 t
  have h13 : ¬ p true 0 5 := fun t => c375 h _x27 t _x35 h11 _x29 h9
  exact c3538 h h13 _x23 _x22 _x41 _x40 _x30 _x29 h10 h12 _x35 h11
theorem c6326 (_x41 : ¬ p true 4 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c719 h _x27 _x25 t _x38 _x35 _x36
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p true 0 3 := fun t => c6325 h t _x41 h1 _x36 _x25 _x22 _x3 _x30 _x40 _x35 _x23 _x27 _x29
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c1058 h _x22 _x23 h4 t _x30 h0 _x40 _x41)
  have h6 : ¬ p true 1 2 := fun t => c379 h _x27 h5 _x38 _x29 t _x36
  have h7 : ¬ p true 1 6 := fun t => c377 h _x27 h5 _x35 _x33 _x29 t
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  exact c200 h _x3 h2 h8 h9 h3 h1
theorem c6327 (_x36 : p true 2 6) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 3 4 := fun t => c719 h _x27 _x25 t _x38 _x35 _x36
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c6326 h t _x36 _x25 _x22 _x3 _x30 _x40 _x35 _x33 _x23 _x38 _x27 _x29)
  have h3 : ¬ p true 0 5 := fun t => c727 h t _x25 h2 _x36 _x33 _x38
  have h4 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 _x35 _x36 h2
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c1061 h _x22 _x23 h4 h3 _x30 t h1 _x40)
  have h7 : ¬ p false 3 6 := fun t => c3124 h _x38 h6 _x36 t h0 h2 _x35 _x29 h5 _x3
  have h8 : ¬ p true 3 6 := fun t => c711 h _x27 _x25 h6 _x35 _x38 t
  exact c18 h h7 h8
theorem c6328 (_x22 : ¬ p true 0 1) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x9 : p false 1 4) (_x40 : ¬ p true 4 5) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 0 4 := fun t => c4880 h _x14 t _x3 h2 h3
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c6327 h t h5 _x22 _x3 _x30 _x40 h1 _x33 _x23 _x38 _x27 _x29
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c400 h h2 h3 _x9 h0 t h7
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c707 h _x27 h5 t _x33 _x38 h9
  have h11 : ¬ p true 3 4 := fun t => c715 h _x27 h5 t _x33 h1 h9
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : ¬ p false 1 6 := fun t => c180 h _x3 h3 t h7 h12 h13
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c377 h _x27 t h1 _x33 _x29 h15
  have h17 : ¬ p true 1 5 := fun t => c3484 h h16 _x23 _x22 t _x30 _x40 _x33 h11 h15 h10 h1
  have h18 : ¬ p true 1 2 := fun t => c3542 h h16 _x23 _x22 _x40 _x30 h11 h15 _x38 h10 h1 t
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  exact c80 h _x3 h2 h20 h19 h0 h13
theorem c6329 (_x25 : p true 0 4) (_x3 : p false 0 3) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c6319 h t _x40 _x12 _x17 _x6 _x29)
  have h7 : ¬ p true 1 4 := fun t => c6324 h t _x40 _x12 _x17 _x6 _x29
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c6328 h t _x3 h7 h6 _x40 h1 h5 h4 h3 h0 _x29)
  have h9 : ¬ p true 2 6 := fun t => c279 h h0 h8 _x29 h3 h2 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : ¬ p true 5 6 := fun t => c275 h h0 h8 _x29 h5 h2 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c668 h _x3 h11 h10 h14 h12 t
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p false 0 1 := fun t => c400 h h11 t h6 h12 h14 h10
  have h18 : ¬ p true 2 4 := fun t => c43 h _x25 h8 _x29 h3 h2 t
  have h19 : ¬ p true 1 5 := fun t => c59 h _x25 h8 t h2 h5 h16
  have h20 : ¬ p true 1 2 := fun t => c31 h _x25 h8 t h2 h3 h16
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c6316 h h20 h19 t h9 h13 _x25 _x3 _x40 h2 h4 h3 h0)
  have h24 : ¬ p false 4 6 := fun t => c5897 h h6 h12 t h14 h22 h10 h11 h17 h21 h15 _x12 _x17 _x6
  have h25 : ¬ p true 4 6 := fun t => c731 h h0 h23 h2 h5 h16 t
  exact c20 h h24 h25
theorem c6330 (_x3 : p false 0 3) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c6324 h t _x40 _x12 _x17 _x6 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c6319 h t _x40 _x12 _x17 _x6 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c6328 h t _x3 h0 h1 _x40 h3 h5 h6 h8 h9 _x29)
  have h11 : ¬ p true 2 6 := fun t => c279 h h9 h10 _x29 h8 h4 t
  have h12 : ¬ p true 5 6 := fun t => c275 h h9 h10 _x29 h5 h4 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : ¬ p false 3 4 := fun t => c668 h _x3 h7 h13 h14 h2 t
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c6329 h t _x3 _x40 _x12 _x17 _x6 _x29
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c464 h h18 h7 h13 h14 t h1
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : ¬ p true 3 6 := fun t => c287 h h9 h10 h20 h4 h5 t
  have h22 : ¬ p true 4 6 := fun t => c527 h h9 h10 h20 h8 h16 t
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h24 : ¬ p false 2 4 := fun t => c640 h _x3 h7 t h2 h14 h23
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h26 : ¬ p true 0 3 := fun t => c61 h t h10 h20 h4 h25 h16
  have h27 : ¬ p true 0 5 := fun t => c39 h t h10 _x29 h16 h25 h4
  exact c1137 h h6 h26 h17 h27 h11 h21 h22 h12
theorem c6331 (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x9 : p false 1 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 1 5 := fun t => c464 h h2 _x2 h1 h0 t _x9
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c287 h _x27 _x22 h4 _x35 _x33 t
  have h6 : ¬ p true 1 6 := fun t => c359 h _x27 _x24 _x33 _x35 h4 t
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c1852 h _x25 _x30 t _x40 h6 _x36 h5 _x42)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c1847 h _x25 _x30 t _x40 h6 _x36 h5 _x42)
  exact c61 h _x24 _x22 h4 _x35 h7 h8
theorem c6332 (_x37 : p true 3 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c6319 h t _x40 _x12 _x17 _x6 _x29)
  have h8 : ¬ p true 1 4 := fun t => c6324 h t _x40 _x12 _x17 _x6 _x29
  have h9 : ¬ p false 0 3 := fun t => c6330 h t _x40 _x12 _x17 _x6 _x29
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c279 h h3 _x22 _x29 h2 h1 t
  have h12 : ¬ p true 5 6 := fun t => c275 h h3 _x22 _x29 h6 h1 t
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c6331 h t h12 h11 _x22 h10 h8 h7 _x40 h1 h6 h5 h3)
  have h14 : ¬ p true 2 4 := fun t => c43 h h13 _x22 _x29 h2 h1 t
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h19 : ¬ p false 0 1 := fun t => c400 h h5 t h7 h16 h18 h17
  have h20 : ¬ p true 1 5 := fun t => c59 h h13 _x22 t h1 h6 _x37
  have h21 : ¬ p true 1 2 := fun t => c31 h h13 _x22 t h1 h2 _x37
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h23 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h21)
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c1549 h h4 h21 h14 h11 t h20 _x40 h12)
  have h25 : ¬ p false 0 4 := fun t => c464 h t h5 h17 h18 h22 h7
  have h26 : ¬ p true 1 6 := fun t => c377 h h3 h24 h1 h6 _x29 t
  have h27 : ¬ p true 4 6 := fun t => c731 h h3 h24 h1 h6 _x37 t
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h26)
  have h29 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h27)
  have h30 : ¬ p false 0 5 := fun t => c5863 h h5 h13 _x37 h29 h3 t h7 h15 h28 _x29
  have h31 : p false 3 4 := Classical.byContradiction (fun t => c5897 h h7 h16 h29 h18 h22 h17 h5 h19 h15 t _x12 _x17 _x6)
  have h32 : ¬ p false 1 3 := fun t => c788 h t h23 h17 h18 h16 h31
  have h33 : ¬ p false 3 6 := fun t => c756 h h22 h23 h15 h31 t h18
  exact c969 h h19 h25 h30 _x6 h32 _x12 _x17 h33
theorem c6333 (_x32 : ¬ p true 1 6) (_x10 : p false 1 5) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x30 : ¬ p true 1 4) (_x9 : p false 1 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 1 3 := fun t => c804 h _x10 t h1 h0 h2 h3
  have h5 : ¬ p false 0 4 := fun t => c464 h t _x2 h2 h3 _x10 _x9
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 0 1 := fun t => c400 h _x2 t _x9 h6 h3 h2
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c1837 h _x30 _x34 _x37 _x40 _x32 _x36 t _x42)
  have h12 : ¬ p false 0 5 := fun t => c458 h t _x2 h2 h10 _x9 h6
  have h13 : ¬ p true 1 2 := fun t => c267 h h9 _x22 t _x35 h8 h11
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c969 h h7 h5 h12 _x6 h4 _x12 _x17 t)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  exact c778 h _x10 h15 h2 h14 h1 h6
theorem c6334 (_x31 : ¬ p true 1 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c6332 h t _x22 _x40 _x12 _x17 _x6 _x29
  have h1 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c6319 h t _x40 _x12 _x17 _x6 _x29)
  have h9 : ¬ p true 1 4 := fun t => c6324 h t _x40 _x12 _x17 _x6 _x29
  have h10 : ¬ p false 0 3 := fun t => c6330 h t _x40 _x12 _x17 _x6 _x29
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c279 h h4 _x22 _x29 h3 h2 t
  have h13 : ¬ p true 5 6 := fun t => c275 h h4 _x22 _x29 h7 h2 t
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c6331 h t h13 h12 _x22 h11 h9 h8 _x40 h2 h7 h6 h4)
  have h15 : ¬ p true 2 4 := fun t => c43 h h14 _x22 _x29 h3 h2 t
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c6333 h t h16 h0 h15 h13 h12 _x22 h9 h8 _x40 h2 _x12 h6 _x17 _x6)
  have h18 : ¬ p true 0 5 := fun t => c377 h h4 t h2 h7 _x29 h17
  have h19 : ¬ p true 1 2 := fun t => c365 h h4 h11 h3 h2 t h17
  exact c1549 h h5 h19 h15 h12 h18 _x31 _x40 h13
theorem c6335 (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c6330 h t _x40 _x12 _x17 _x6 _x29
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p true 1 4 := fun t => c6324 h t _x40 _x12 _x17 _x6 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c6319 h t _x40 _x12 _x17 _x6 _x29)
  have h4 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p true 2 6 := fun t => c279 h h10 _x22 _x29 h9 h5 t
  have h12 : ¬ p true 5 6 := fun t => c275 h h10 _x22 _x29 h6 h5 t
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c6331 h t h12 h11 _x22 h1 h2 h3 _x40 h5 h6 h8 h10)
  have h14 : ¬ p true 2 4 := fun t => c43 h h13 _x22 _x29 h9 h5 t
  have h15 : ¬ p true 3 4 := fun t => c6332 h t _x22 _x40 _x12 _x17 _x6 _x29
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c6334 h t _x22 _x40 _x12 _x17 _x6 _x29)
  have h17 : ¬ p true 3 6 := fun t => c287 h h10 _x22 h16 h5 h6 t
  have h18 : ¬ p true 1 6 := fun t => c359 h h10 h1 h6 h5 h16 t
  exact c1837 h h2 h14 h15 _x40 h18 h11 h17 h12
theorem c6336 (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c412 h _x2 _x1 t _x19 _x20 _x15
  have h1 : ¬ p false 1 3 := fun t => c160 h _x2 _x1 t _x16 _x20 _x15
  exact c1680 h _x3 h1 _x12 _x18 _x5 h0 _x14 _x21
theorem c6337 (_x11 : p false 1 6) (_x16 : p false 3 4) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c172 h _x2 _x1 _x9 _x16 t _x15
  have h1 : ¬ p false 5 6 := fun t => c400 h _x2 _x1 _x9 _x19 t _x15
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p false 0 5 := fun t => c458 h t _x2 _x15 _x11 _x9 _x19
  have h7 : ¬ p false 4 6 := fun t => c6336 h t h6 h0 _x16 h1 _x15 _x1 _x3 _x19 _x14 _x12 _x2
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 0 4 := fun t => c677 h t h3 h5 h4 h2 h8
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c460 h h10 _x2 _x15 _x11 t _x19
  have h12 : ¬ p false 1 3 := fun t => c218 h h10 _x2 _x15 _x11 t _x16
  exact c1680 h _x3 h12 _x12 h0 h6 h11 _x14 h1
theorem c6338 (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x22 : ¬ p true 0 1) (_x3 : ¬ p false 0 3) (_x30 : ¬ p true 1 4) (_x9 : p false 1 4) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 1 5 := fun t => c3484 h _x26 _x23 _x22 t _x30 _x40 h3 _x37 _x32 _x34 _x35
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c94 h h0 h4 h5 h1 t h7
  exact c6288 h h0 h8 _x3 h7 h2 _x9 _x7 _x21 _x12 h4 _x17 _x6
theorem c6339 (_x37 : ¬ p true 3 4) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 0 3 := fun t => c6330 h t _x40 _x12 _x17 _x6 _x29
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c6319 h t _x40 _x12 _x17 _x6 _x29)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c6335 h t _x40 _x12 _x17 _x6 _x29
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c400 h h8 h10 h6 h5 t _x15
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c347 h h0 h2 _x29 t h4 h12
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : ¬ p true 1 4 := fun t => c6324 h t _x40 _x12 _x17 _x6 _x29
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h19 : ¬ p false 1 6 := fun t => c6337 h t h18 _x15 h10 h1 h6 h5 h3 _x12 h8
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : ¬ p true 0 5 := fun t => c377 h h0 t h4 h16 _x29 h20
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c6338 h t h21 h20 _x37 h14 h11 h9 h1 h15 h6 _x40 h4 _x12 h7 _x17 _x6)
  have h24 : ¬ p false 4 6 := fun t => c390 h h22 h10 h14 _x15 t h5
  have h25 : ¬ p true 4 6 := fun t => c811 h h20 _x29 h17 h4 h23 t
  exact c20 h h24 h25
theorem c6340 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 0 3 := fun t => c6330 h t _x40 _x12 _x17 _x6 _x29
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c6319 h t _x40 _x12 _x17 _x6 _x29)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c6335 h t _x40 _x12 _x17 _x6 _x29
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c400 h h8 h10 h6 h5 t _x15
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c347 h h0 h2 _x29 t h4 h12
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h16 : ¬ p false 1 6 := fun t => c6337 h t _x16 _x15 h10 h1 h6 h5 h3 _x12 h8
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c377 h h0 t h4 h15 _x29 h17
  have h19 : ¬ p true 1 5 := fun t => c359 h h0 h2 h15 h4 t h17
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h22 : ¬ p false 1 3 := fun t => c70 h h20 h8 h14 t _x16 h5
  exact c6288 h h20 h22 h1 h21 h5 h6 h14 h11 _x12 h8 _x17 _x6
theorem c6341 (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c6340 h t _x15 _x40 _x12 _x17 _x6 _x29
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 0 3 := fun t => c6330 h t _x40 _x12 _x17 _x6 _x29
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c6319 h t _x40 _x12 _x17 _x6 _x29)
  have h8 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p true 0 1 := fun t => c6335 h t _x40 _x12 _x17 _x6 _x29
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c400 h h9 h11 h7 h6 t _x15
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c347 h h1 h3 _x29 t h5 h13
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c1719 h h2 _x12 h0 _x17 _x6 _x11 t h12)
  have h19 : ¬ p true 0 5 := fun t => c377 h h1 t h5 h16 _x29 h17
  have h20 : ¬ p false 0 5 := fun t => c390 h t h11 h15 _x15 h18 h6
  exact c5 h h20 h19
theorem c6342 (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c6335 h t _x40 _x12 _x17 _x6 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p false 0 3 := fun t => c6330 h t _x40 _x12 _x17 _x6 _x29
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c6319 h t _x40 _x12 _x17 _x6 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p false 5 6 := fun t => c400 h h10 h1 h4 h5 t _x15
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c6339 h t _x15 _x40 _x12 _x17 _x6 _x29)
  have h15 : ¬ p true 0 4 := fun t => c715 h h11 t h14 h8 h7 h13
  have h16 : ¬ p true 2 4 := fun t => c683 h h11 h3 h14 t h7 h13
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : ¬ p false 3 4 := fun t => c6340 h t _x15 _x40 _x12 _x17 _x6 _x29
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c6341 h t _x15 _x40 _x12 _x17 _x6 _x29)
  have h21 : ¬ p false 0 5 := fun t => c458 h t h10 _x15 h20 h4 h5
  have h22 : ¬ p false 1 5 := fun t => c460 h h17 h10 _x15 h20 t h5
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c1685 h h2 t _x12 h19 h21 h22 h6 h12)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c1670 h h2 _x12 h19 t h21 h22 h6 h12)
  exact c162 h h17 h1 h23 h24 _x15 h18
theorem c6343 (_x26 : p true 0 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 _x35 _x36
  have h1 : ¬ p true 1 5 := fun t => c351 h _x27 _x24 _x29 t _x35 _x36
  have h2 : ¬ p true 4 6 := fun t => c689 h _x26 _x24 _x37 t _x36 _x35
  have h3 : ¬ p true 1 2 := fun t => c379 h _x27 _x26 _x38 _x29 t _x36
  have h4 : ¬ p true 2 4 := fun t => c737 h _x27 _x26 _x38 _x37 t _x36
  have h5 : ¬ p true 1 6 := fun t => c377 h _x27 _x26 _x35 _x33 _x29 t
  exact c1299 h _x22 h3 h1 h5 h0 h4 _x40 h2
theorem c6344 (_x13 : p false 2 4) (_x11 : p false 1 6) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c428 h _x2 _x1 _x11 t _x19 _x13
  have h1 : ¬ p false 4 6 := fun t => c448 h _x5 _x2 _x13 t _x11 _x10
  exact c1718 h _x3 _x12 _x16 _x17 _x6 _x15 h1 h0
theorem c6345 (_x11 : p false 1 6) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 0 4 := fun t => c719 h h1 t h4 h2 h0 h3
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p false 2 4 := fun t => c6344 h t _x11 _x5 _x16 _x10 _x15 _x1 _x3 _x19 _x12 _x2 _x17 _x6
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c691 h h1 h7 h2 h0 h9 t
  have h11 : ¬ p true 5 6 := fun t => c683 h h1 h7 h4 h9 h0 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : ¬ p false 1 2 := fun t => c438 h _x5 _x2 t _x11 h12 _x19
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c1416 h h14 h8 _x14 _x15 _x3 t _x16 _x17)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c5965 h h6 _x10 _x17 _x9 t h14 _x1 _x19 _x5 h12 h13 _x11 _x16)
  exact c588 h _x5 h6 _x9 h15 h16 h13
theorem c6346 (_x16 : ¬ p false 3 4) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c6330 h t _x40 _x12 _x17 _x6 _x29
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 2 6 := fun t => c6342 h t _x40 _x12 _x17 _x6 _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 1 5 := fun t => c351 h h4 h1 _x29 t h3 h6
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c6335 h t _x40 _x12 _x17 _x6 _x29
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c6319 h t _x40 _x12 _x17 _x6 _x29)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h14 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h18 : ¬ p true 0 5 := fun t => c6343 h t h17 h6 h9 h1 _x40 h3 h13 h16 h4 _x29
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c6345 h t h19 _x16 h8 h5 h10 h0 h11 h12 h2 _x12 h15 _x17 _x6
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c1720 h h0 _x12 _x16 _x17 _x6 h20 h5 t)
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c1721 h h0 _x12 _x16 _x17 _x6 h20 h5 t)
  have h24 : ¬ p true 1 2 := fun t => c365 h h4 h1 h16 h3 t h21
  have h25 : ¬ p false 1 2 := fun t => c432 h h19 h15 t h11 h23 h22
  exact c7 h h25 h24
theorem c6347 (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 1 2 := fun t => c365 h h2 h0 h1 _x35 t h3
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : ¬ p false 1 3 := fun t => c70 h _x5 _x2 h5 t _x16 _x19
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c6288 h _x5 h6 _x3 _x10 _x19 _x9 h5 t _x12 _x2 _x17 _x6)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c1731 h _x3 h6 _x12 _x17 _x6 _x11 _x15 t)
  exact c432 h _x5 _x2 h5 _x9 h8 h7
theorem c6348 (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 4 := fun t => c428 h _x2 _x1 _x11 _x21 _x19 t
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c691 h _x27 h1 h2 _x35 h4 t
  have h6 : ¬ p true 0 4 := fun t => c711 h _x27 t h4 _x35 h2 h0
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : ¬ p false 1 3 := fun t => c504 h _x5 _x1 t _x16 h7 _x21
  exact c6009 h _x9 h7 _x17 _x3 _x1 h9 h8 _x18 _x11 _x21 _x10 _x19 _x5
theorem c6349 (_x5 : p false 0 5) (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c6346 h t _x40 _x12 _x17 _x6 _x29)
  have h1 : ¬ p false 0 3 := fun t => c6330 h t _x40 _x12 _x17 _x6 _x29
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p false 2 6 := fun t => c6342 h t _x40 _x12 _x17 _x6 _x29
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c351 h h5 h2 _x29 t h4 h7
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p true 0 1 := fun t => c6335 h t _x40 _x12 _x17 _x6 _x29
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c6319 h t _x40 _x12 _x17 _x6 _x29)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c6347 h t _x5 h0 h9 h6 h1 h12 h13 h4 _x12 h15 _x17 _x6)
  have h18 : ¬ p false 3 6 := fun t => c5996 h h17 h7 t h9 h13 _x5 h0 _x12 h16 _x6 _x29
  have h19 : ¬ p false 5 6 := fun t => c6348 h t h18 h17 _x5 h0 h9 h11 h1 h12 h13 h4 h15 _x17 h5
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c347 h h5 h2 _x29 t h4 h20
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h21)
  have h23 : ¬ p false 1 3 := fun t => c70 h _x5 h15 h22 t h0 h13
  exact c6288 h _x5 h23 h1 h9 h13 h12 h22 h19 _x12 h15 _x17 _x6
theorem c6351 (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1301 h _x22 _x28 _x31 _x32 t _x34 _x37 _x40)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c2440 h _x32 _x31 _x28 t _x40 _x36 _x38 _x37 _x34 _x35 _x27)
  exact c677 h h0 _x24 _x33 _x35 _x42 h1
theorem c6352 (_x34 : p true 2 4) (_x42 : p true 5 6) (_x22 : ¬ p true 0 1) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c6058 h _x34 _x42 _x22 _x35 _x24 _x40 _x32 _x28 _x31 t _x26 _x33 _x38 _x27)
  exact c707 h _x27 h0 _x34 _x33 _x38 _x42
theorem c6353 (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x26 : p true 0 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c6351 h t _x42 _x37 _x32 _x28 _x31 _x36 _x22 _x24 _x40 _x35 _x33 _x38 _x27)
  exact c6352 h h0 _x42 _x22 _x26 _x24 _x40 _x32 _x35 _x28 _x31 _x27 _x33 _x38
theorem c6354 (_x40 : ¬ p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p false 0 3 := fun t => c6330 h t _x40 _x12 _x17 _x6 _x29
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c6335 h t _x40 _x12 _x17 _x6 _x29
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c6342 h t _x40 _x12 _x17 _x6 _x29
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 1 5 := fun t => c351 h h6 h9 _x29 t h1 h13
  have h15 : ¬ p false 0 5 := fun t => c6349 h t _x40 _x12 _x17 _x6 _x29
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c379 h h6 h16 h5 _x29 t h13
  have h18 : ¬ p true 1 6 := fun t => c377 h h6 h16 h1 h2 _x29 t
  have h19 : ¬ p true 3 4 := fun t => c6343 h h16 t h13 h10 h9 _x40 h1 h2 h5 h6 _x29
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h17)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : ¬ p true 5 6 := fun t => c6353 h t h19 h18 h17 h16 h14 h13 h10 h9 _x40 h1 h2 h5 h6
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h24 : ¬ p false 2 4 := fun t => c428 h h4 h11 h21 h23 h7 t
  have h25 : ¬ p false 0 4 := fun t => c440 h t h4 h20 h21 h23 h7
  exact c912 h h8 h25 h15 _x6 _x12 h24 h0 h12
theorem c6355 (_x36 : p true 2 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c6354 h t _x12 _x17 _x6 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 4 6 := fun t => c675 h h1 h5 h4 h3 h0 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 0 4 := fun t => c725 h h1 t h0 h10 h4 _x36
  have h12 : ¬ p true 0 1 := fun t => c279 h h1 t _x29 h10 h3 _x36
  have h13 : ¬ p true 3 4 := fun t => c687 h h1 h5 t h0 h3 _x36
  have h14 : ¬ p true 1 5 := fun t => c351 h h1 h5 _x29 t h3 _x36
  have h15 : ¬ p true 2 4 := fun t => c695 h h1 h5 h10 h0 t _x36
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h20 : ¬ p false 5 6 := fun t => c416 h h9 h16 h18 t h7 h19
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 1 2 := fun t => c347 h h1 h5 _x29 t h3 h21
  have h23 : ¬ p true 1 4 := fun t => c551 h h1 h5 _x29 t h0 h21
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c1300 h h12 h22 h14 t h11 h15 h13 h6)
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  have h26 : ¬ p true 0 5 := fun t => c353 h t h5 _x29 h24 _x36 h3
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h26)
  have h28 : ¬ p false 2 6 := fun t => c462 h h27 h9 t h7 h25 h18
  have h29 : ¬ p false 1 6 := fun t => c448 h h27 h9 h19 h7 t h18
  have h30 : ¬ p false 1 3 := fun t => c94 h h27 h9 h19 h17 t h18
  exact c1730 h _x3 h30 _x12 _x17 _x6 h29 h28 h20
theorem c6356 (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x9 : p false 1 4) (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x15 : p false 2 6) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c1300 h _x22 _x28 _x31 _x32 t _x34 _x37 _x41)
  have h3 : ¬ p false 3 6 := fun t => c172 h _x2 h0 _x9 h1 t _x15
  have h4 : ¬ p true 3 6 := fun t => c723 h _x27 h2 _x40 _x35 _x33 t
  exact c18 h h3 h4
theorem c6357 (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c172 h _x2 _x1 _x9 _x16 t _x15
  have h1 : ¬ p false 1 3 := fun t => c160 h _x2 _x1 t _x16 _x20 _x15
  exact c1678 h _x3 h1 _x12 h0 _x5 _x14 _x19 _x21
theorem c6358 (_x31 : ¬ p true 1 5) (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 2 4 := fun t => c671 h _x27 h0 h1 t _x40 _x42
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 1 4 := fun t => c551 h _x27 h0 _x29 t _x40 _x42
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 0 1 := fun t => c275 h _x27 t _x29 h1 h6 _x42
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p true 4 6 := fun t => c675 h _x27 h0 h1 h6 _x40 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h12 : ¬ p false 4 5 := fun t => c412 h _x2 h8 h11 t h10 _x15
  have h13 : ¬ p false 0 5 := fun t => c462 h t _x2 _x15 h10 h5 h11
  have h14 : ¬ p false 5 6 := fun t => c416 h _x2 h8 h11 t h10 h3
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h16 : ¬ p true 1 6 := fun t => c377 h _x27 h15 h6 h1 _x29 t
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c6356 h t h16 _x31 h5 h2 h7 _x28 _x15 h9 _x40 h6 h1 _x2 _x27)
  have h18 : ¬ p true 0 4 := fun t => c715 h _x27 t h17 h1 h6 _x42
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c6357 h t h14 h13 h12 h5 h8 _x15 h10 _x3 _x14 _x12 _x2
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c1668 h _x3 _x12 h20 t h13 _x14 h12 h14)
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c1683 h _x3 t _x12 h20 h13 _x14 h12 h14)
  exact c162 h h19 h8 h22 h21 _x15 h3
theorem c6359 (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c1685 h _x3 _x8 _x12 _x16 _x5 t _x14 _x21)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1683 h _x3 _x8 _x12 _x16 _x5 _x14 t _x21)
  exact c412 h _x2 _x1 h0 h1 _x20 _x15
theorem c6360 (_x5 : ¬ p false 0 5) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c6359 h t _x5 _x8 _x16 _x1 _x15 _x20 _x3 _x14 _x12 _x2)
  have h1 : ¬ p false 4 5 := fun t => c400 h _x2 _x1 _x9 t h0 _x15
  have h2 : ¬ p false 1 5 := fun t => c464 h _x4 _x2 _x15 h0 t _x9
  exact c1686 h _x3 _x8 _x12 _x16 _x5 h2 _x14 h1
theorem c6361 (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c6360 h t _x8 _x4 _x16 _x9 _x1 _x15 _x20 _x3 _x14 _x12 _x2)
  have h1 : ¬ p false 1 5 := fun t => c462 h h0 _x2 _x15 _x20 _x9 t
  have h2 : ¬ p false 5 6 := fun t => c384 h h0 _x1 _x7 _x13 _x20 t
  have h3 : ¬ p false 4 5 := fun t => c418 h h0 _x1 _x11 _x15 _x13 t
  exact c2185 h _x8 _x12 _x3 h3 h2 _x11 _x14 _x7 h1 _x4 _x2
theorem c6362 (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c462 h _x5 _x2 _x15 _x20 _x9 t
  have h1 : ¬ p false 5 6 := fun t => c384 h _x5 _x1 _x7 _x13 _x20 t
  have h2 : ¬ p false 4 5 := fun t => c418 h _x5 _x1 _x11 _x15 _x13 t
  exact c1667 h _x3 _x12 _x16 _x18 h0 _x14 h2 h1
theorem c6363 (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c1670 h _x3 _x12 _x16 _x18 _x5 t _x14 _x21)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1668 h _x3 _x12 _x16 _x18 _x5 _x14 t _x21)
  exact c412 h _x2 _x1 h0 h1 _x20 _x15
theorem c6364 (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c6361 h t _x4 _x16 _x11 _x13 _x9 _x1 _x7 _x15 _x20 _x3 _x14 _x12 _x2)
  have h1 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 h0 t _x15 _x13
  have h2 : ¬ p false 0 5 := fun t => c6362 h t h1 _x16 _x11 _x13 _x9 _x1 _x7 _x15 _x20 _x3 _x14 _x12 _x2
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c6363 h t h2 h1 _x16 _x1 _x15 _x20 _x3 _x14 _x12 _x2)
  have h4 : ¬ p false 4 5 := fun t => c400 h _x2 _x1 _x9 t h3 _x15
  have h5 : ¬ p false 1 5 := fun t => c464 h _x4 _x2 _x15 h3 t _x9
  exact c1671 h _x3 _x12 _x16 h1 h2 h5 _x14 h4
theorem c6365 (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x42 : p true 5 6) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 0 4 := fun t => c715 h _x27 t h2 h1 h0 _x42
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  exact c6364 h h4 _x16 _x2 _x11 _x13 _x9 _x1 _x7 _x15 _x20 _x3 _x14 _x12
theorem c6366 (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 3 := fun t => c160 h _x2 _x1 t _x16 _x20 _x15
  have h1 : ¬ p false 3 6 := fun t => c172 h _x2 _x1 _x9 _x16 t _x15
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c6357 h _x16 t _x5 _x19 _x9 _x1 _x15 _x20 _x3 _x14 _x12 _x2)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c1681 h _x3 h0 _x12 h1 _x5 t _x14 _x19)
  exact c464 h _x4 _x2 _x15 h2 h3 _x9
theorem c6367 (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 4 6 := fun t => c675 h _x27 h3 h2 h1 _x40 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 0 1 := fun t => c275 h _x27 t _x29 h2 h1 _x42
  have h7 : ¬ p true 1 4 := fun t => c551 h _x27 h3 _x29 t _x40 _x42
  have h8 : ¬ p true 2 4 := fun t => c671 h _x27 h3 h2 t _x40 _x42
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c6358 h t _x42 _x28 _x15 _x3 _x40 _x14 _x12 _x2 _x27 _x29)
  have h13 : ¬ p true 1 6 := fun t => c359 h _x27 h3 h2 h1 h12 t
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c6365 h t h14 h11 h10 h9 _x42 h0 _x15 h5 _x3 _x14 _x12 _x2 _x27)
  have h16 : ¬ p false 3 6 := fun t => c172 h _x2 h9 h10 h15 t _x15
  have h17 : ¬ p false 4 5 := fun t => c6337 h h14 h15 _x15 h9 _x3 h10 t _x14 _x12 _x2
  have h18 : ¬ p false 1 3 := fun t => c160 h _x2 h9 t h15 h5 _x15
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h20 : ¬ p true 0 4 := fun t => c603 h _x27 t _x40 h12 _x29 h19
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c6366 h t h21 h17 h15 h10 h9 _x15 h5 _x3 _x14 _x12 _x2)
  have h23 : ¬ p false 1 5 := fun t => c462 h h22 _x2 _x15 h5 h10 t
  have h24 : ¬ p false 5 6 := fun t => c384 h h22 h9 h0 h11 h5 t
  exact c1677 h _x3 h18 _x12 h16 h23 _x14 h17 h24
theorem c6368 (_x13 : p false 2 4) (_x8 : ¬ p false 1 3) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t _x21 _x20 _x13
  have h4 : ¬ p false 0 5 := fun t => c384 h t _x1 _x7 _x13 _x20 _x21
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h6 : ¬ p true 1 6 := fun t => c359 h _x27 h0 h2 h1 h5 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 h7 _x21 t _x13
  have h9 : ¬ p false 3 6 := fun t => c184 h _x2 _x1 h7 t _x16 _x13
  exact c1681 h _x3 _x8 _x12 h9 h4 h3 _x14 h8
theorem c6369 (_x39 : p true 3 6) (_x34 : p true 2 4) (_x8 : ¬ p false 1 3) (_x1 : p false 0 1) (_x42 : ¬ p true 5 6) (_x7 : p false 1 2) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 0 5 := fun t => c739 h _x27 t _x40 _x34 _x33 _x39
  have h2 : ¬ p true 0 4 := fun t => c711 h _x27 t _x34 h0 _x38 _x39
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  exact c4059 h _x7 _x8 _x34 _x38 _x33 _x14 _x41 _x42 _x27 h3 h4 _x2 _x1
theorem c6370 (_x16 : p false 3 4) (_x1 : p false 0 1) (_x28 : ¬ p true 1 2) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c6367 h t _x28 _x15 _x3 _x40 _x14 _x12 _x2 _x27 _x29
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 4 6 := fun t => c675 h _x27 h5 h4 h3 _x40 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p false 1 3 := fun t => c160 h _x2 _x1 t _x16 h7 _x15
  have h10 : ¬ p false 2 4 := fun t => c6368 h t h9 _x16 _x1 h1 h2 h7 _x3 _x14 _x12 _x2 _x27
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c6369 h t h11 h9 _x1 h0 h2 h6 _x40 _x14 h4 _x2 h8 _x27
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t _x16 h13 _x15
  have h15 : ¬ p false 0 4 := fun t => c150 h t _x1 h2 _x15 h13 _x16
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c1636 h _x3 h9 _x12 _x17 h15 h14 h10 t)
  have h18 : ¬ p true 0 5 := fun t => c111 h t h5 _x29 h16 h11 h3
  have h19 : ¬ p false 0 5 := fun t => c390 h t _x1 h2 _x15 h7 h17
  exact c5 h h19 h18
theorem c6371 (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x34 : p true 2 4) (_x16 : ¬ p false 3 4) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x36 : ¬ p true 2 6) (_x3 : ¬ p false 0 3) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 5 6 := fun t => c6367 h t _x28 h1 _x3 _x40 _x14 _x12 _x2 _x27 _x29
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 4 6 := fun t => c675 h _x27 h5 h4 h3 _x40 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 1 4 := fun t => c111 h h8 h5 _x29 t _x34 h3
  have h10 : ¬ p true 3 6 := fun t => c739 h _x27 h8 _x40 _x34 h4 t
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c1397 h _x22 _x28 h9 t _x36 h10 h6 h2)
  have h13 : ¬ p true 0 4 := fun t => c137 h h8 t _x34 h4 _x29 h12
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c6360 h _x5 t h14 _x16 h11 h0 h1 h7 _x3 _x14 _x12 _x2)
  exact c222 h h14 _x2 h1 _x18 h15 h11
theorem c6372 (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x36 : ¬ p true 2 6) (_x3 : ¬ p false 0 3) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : ¬ p false 3 4 := fun t => c6370 h t h2 _x28 h1 _x3 _x40 _x14 _x12 _x2 _x17 _x27 _x29
  have h4 : ¬ p true 5 6 := fun t => c6367 h t _x28 h1 _x3 _x40 _x14 _x12 _x2 _x27 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p true 4 6 := fun t => c675 h _x27 h9 h8 h7 _x40 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c6371 h t _x18 h0 h3 _x22 _x28 _x36 _x3 _x40 _x14 _x12 _x2 _x27 _x29)
  have h14 : ¬ p false 1 4 := fun t => c432 h h13 _x2 h6 t h11 h5
  have h15 : ¬ p false 4 5 := fun t => c390 h h13 h2 h6 h1 h11 t
  have h16 : ¬ p false 1 3 := fun t => c312 h h13 _x2 h6 t _x18 h5
  have h17 : ¬ p false 0 4 := fun t => c4059 h h6 h16 h0 h12 h8 _x14 h10 h4 _x27 h13 t _x2 h2
  exact c1636 h _x3 h16 _x12 _x17 h17 h14 _x13 h15
theorem c6373 (_x13 : ¬ p false 2 4) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x36 : ¬ p true 2 6) (_x3 : ¬ p false 0 3) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 5 6 := fun t => c6367 h t _x28 h1 _x3 _x40 _x14 _x12 h0 _x27 _x29
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p true 4 6 := fun t => c675 h _x27 h7 h6 h5 _x40 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h12 : ¬ p false 3 6 := fun t => c6372 h t _x13 _x22 _x28 _x36 _x3 _x40 _x14 _x12 h0 _x17 _x27 _x29
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c739 h _x27 t _x40 h11 h6 h13
  have h15 : ¬ p true 0 4 := fun t => c711 h _x27 t h11 h5 h10 h13
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c1149 h _x22 _x23 h15 h14 t _x36 h8 h2)
  have h18 : ¬ p false 1 4 := fun t => c432 h h16 h0 h4 t h9 h3
  have h19 : ¬ p true 1 4 := fun t => c575 h _x27 h7 h10 _x40 t h17
  exact c9 h h18 h19
theorem c6374 (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x36 : ¬ p true 2 6) (_x3 : ¬ p false 0 3) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 5 6 := fun t => c6367 h t _x28 h1 _x3 _x40 _x14 _x12 h0 _x27 _x29
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p true 4 6 := fun t => c675 h _x27 h7 h6 h5 _x40 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h11 : ¬ p false 3 4 := fun t => c6370 h t h10 _x28 h1 _x3 _x40 _x14 _x12 h0 _x17 _x27 _x29
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c6373 h t _x22 _x28 _x36 _x3 _x40 _x14 _x12 _x23 _x17 _x27 _x29)
  have h13 : ¬ p false 1 5 := fun t => c416 h h0 h10 t h3 h9 h12
  have h14 : ¬ p false 0 5 := fun t => c384 h t h10 h4 h12 h9 h3
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : ¬ p true 1 6 := fun t => c359 h _x27 h7 h6 h5 h15 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c428 h h0 h10 h17 h3 t h12
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c1671 h _x3 _x12 h11 t h14 h13 _x14 h18)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c1686 h _x3 t _x12 h11 h14 h13 _x14 h18)
  exact c164 h h0 h10 h20 h19 h9 h12
theorem c6375 (_x28 : ¬ p true 1 2) (_x36 : ¬ p true 2 6) (_x3 : ¬ p false 0 3) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 4 6 := fun t => c675 h _x27 h3 h2 h1 _x40 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : ¬ p true 5 6 := fun t => c6367 h t _x28 h0 _x3 _x40 _x14 _x12 h6 _x27 _x29
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c6374 h t _x28 _x36 _x3 _x40 _x14 _x12 _x23 _x17 _x27 _x29)
  have h12 : ¬ p true 0 4 := fun t => c37 h t h11 _x29 h2 h1 _x40
  have h13 : ¬ p true 1 4 := fun t => c55 h h3 h11 t _x40 h1 h2
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : ¬ p false 1 5 := fun t => c464 h h14 h6 h0 h10 t h15
  have h17 : ¬ p false 0 5 := fun t => c468 h t h14 h15 h8 h0 h10
  have h18 : ¬ p true 3 6 := fun t => c6296 h t h5 h10 h11 h14 h1 h2 h6 h7 _x27
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : ¬ p true 1 6 := fun t => c359 h _x27 h3 h2 h1 h19 t
  have h22 : ¬ p false 1 3 := fun t => c222 h h14 h6 h0 h20 t h15
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : ¬ p false 4 5 := fun t => c440 h h14 h6 h8 h23 h10 t
  have h25 : ¬ p false 3 4 := fun t => c198 h h14 h6 h8 h23 h20 t
  exact c1686 h _x3 h22 _x12 h25 h17 h16 _x14 h24
theorem c6376 (_x22 : p true 0 1) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c365 h _x27 _x24 _x38 _x35 _x28 t
  have h1 : ¬ p true 1 4 := fun t => c55 h _x24 _x22 t _x40 _x35 _x33
  have h2 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 _x28 _x35 _x38 t
  have h3 : ¬ p true 3 4 := fun t => c33 h _x24 _x22 _x28 _x35 _x40 t
  have h4 : ¬ p true 2 4 := fun t => c29 h _x24 _x22 _x28 t _x40 _x38
  exact c1857 h _x25 h1 h4 h3 h0 _x36 h2 _x42
theorem c6377 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c6354 h t _x12 _x17 _x6 _x29)
  have h1 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 4 6 := fun t => c675 h h7 h8 h3 h2 h0 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 2 6 := fun t => c6355 h t _x3 _x12 _x17 _x6 _x29
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c6375 h t h11 _x3 h0 h1 _x12 h4 _x17 h7 _x29)
  have h14 : ¬ p true 0 4 := fun t => c109 h t h8 _x29 h13 h2 h0
  have h15 : ¬ p true 5 6 := fun t => c347 h h7 h8 _x29 h13 h2 t
  have h16 : ¬ p true 1 6 := fun t => c365 h h7 h8 h6 h2 h13 t
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h20 : ¬ p true 0 1 := fun t => c6376 h t h15 h14 h13 h11 h8 h0 h2 h3 h6 h7
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c1149 h h20 h4 h14 t h16 h11 h9 h15)
  have h23 : ¬ p true 3 6 := fun t => c375 h h7 h22 h2 h13 _x29 t
  have h24 : ¬ p true 2 4 := fun t => c107 h h22 h8 _x29 h13 t h0
  have h25 : ¬ p true 1 4 := fun t => c115 h h22 h8 h3 h13 t h0
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h24)
  have h28 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h25)
  have h29 : ¬ p false 1 3 := fun t => c222 h h17 h5 h12 h26 t h28
  have h30 : ¬ p false 3 4 := fun t => c172 h h5 h21 h28 t h26 h12
  have h31 : ¬ p false 0 5 := fun t => c444 h t h5 h27 h28 h19 h18
  exact c6360 h h31 h29 h17 h30 h28 h21 h12 h10 _x3 h1 _x12 h5
theorem c6378 (_x26 : p true 0 5) (_x28 : p true 1 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c131 h _x26 _x25 t _x28 _x33 _x38
  have h1 : ¬ p true 2 4 := fun t => c135 h _x26 _x25 t _x28 _x29 _x38
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c168 h _x3 _x1 h2 h3 _x15 _x18
theorem c6379 (_x28 : p true 1 2) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c725 h _x27 _x25 _x40 _x38 _x33 t
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c723 h _x27 _x25 _x40 _x35 _x33 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 1 6 := fun t => c605 h _x27 _x25 _x40 _x38 _x29 t
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : ¬ p true 0 3 := fun t => c109 h _x25 t _x29 _x28 _x35 _x40
  have h7 : ¬ p true 0 5 := fun t => c6378 h t _x28 h1 h3 _x25 h5 _x3 _x33 _x38 _x29
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c1155 h _x22 _x23 h6 h7 h4 h0 h2 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c1156 h _x22 _x23 h6 h7 h4 h0 h2 t)
  have h10 : ¬ p true 2 4 := fun t => c765 h _x29 _x28 t h9 h8 _x38
  have h11 : ¬ p true 1 4 := fun t => c587 h _x27 _x25 t _x29 _x38 h8
  exact c6171 h h10 _x22 h9 h4 h0 h11 _x40 h3 _x33 _x23 _x27 _x29
theorem c6380 (_x42 : p true 5 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c587 h _x27 _x25 t _x29 _x38 _x42
  have h1 : ¬ p true 2 4 := fun t => c707 h _x27 _x25 t _x33 _x38 _x42
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c168 h _x3 _x1 h2 h3 _x15 _x18
theorem c6381 (_x26 : p true 0 5) (_x31 : p true 1 5) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c133 h _x26 _x25 t _x29 _x33 _x35
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c137 h _x26 _x25 t _x33 _x29 _x31
  have h3 : ¬ p false 2 4 := fun t => c168 h _x3 _x1 h1 t _x15 _x18
  exact c13 h h3 h2
theorem c6382 (_x22 : ¬ p true 0 1) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : ¬ p false 0 4 := fun t => c4880 h _x14 t _x3 h1 h2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c723 h _x27 h4 _x40 h0 _x33 t
  have h6 : ¬ p true 2 6 := fun t => c725 h _x27 h4 _x40 _x38 _x33 t
  have h7 : ¬ p true 1 6 := fun t => c605 h _x27 h4 _x40 _x38 _x29 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h10 : ¬ p true 1 2 := fun t => c6379 h t h4 _x22 _x3 _x40 h0 _x33 _x23 _x38 _x27 _x29
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : ¬ p true 5 6 := fun t => c6380 h t h9 h8 h4 h2 _x3 _x33 _x38 _x27 _x29
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c316 h _x3 h1 h11 t h13 h8
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c6381 h t h15 h9 h8 h4 h2 _x3 h0 _x33 _x29
  have h17 : ¬ p true 1 4 := fun t => c3610 h h16 _x23 _x22 t h5 h7 h15 _x33 h12 h6 h0
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : ¬ p true 2 4 := fun t => c3624 h h16 _x23 _x22 h5 h15 _x40 t h7 _x29 h12 h6 h0
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : ¬ p false 2 4 := fun t => c396 h h18 h2 h20 t h9 h13
  exact c13 h h21 h19
theorem c6383 (_x30 : ¬ p true 1 4) (_x22 : p true 0 1) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 _x38 _x40 t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p true 5 6 := fun t => c275 h _x27 _x22 _x29 _x33 _x35 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 _x33 _x35 _x40
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c6296 h t h2 h4 _x22 h6 _x35 _x33 h0 _x38 _x27
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c279 h _x27 _x22 _x29 _x38 _x35 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h12 : ¬ p false 1 2 := fun t => c248 h h6 _x3 h8 h10 t h11
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c6376 h _x22 h3 h5 h13 h9 t _x40 _x35 _x33 _x38 _x27
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c1137 h _x23 h14 h5 t h9 h7 h1 h3)
  have h16 : ¬ p true 3 4 := fun t => c23 h h15 _x22 h13 _x33 t _x40
  have h17 : ¬ p true 1 6 := fun t => c377 h _x27 h15 _x35 _x33 _x29 t
  have h18 : ¬ p true 2 4 := fun t => c35 h h15 _x22 _x29 _x33 t _x40
  exact c1857 h h5 _x30 h18 h16 h17 h9 h7 h3
theorem c6384 (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p false 2 5 := fun t => c6295 h t _x12 _x17 _x6 _x29
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c6354 h t _x12 _x17 _x6 _x29)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c6377 h t _x12 _x17 _x6 _x29)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c6382 h t h8 h7 h5 h4 h0 h2 h3 _x29)
  have h10 : ¬ p true 2 6 := fun t => c279 h h3 h9 _x29 h2 h6 t
  have h11 : ¬ p true 5 6 := fun t => c275 h h3 h9 _x29 h4 h6 t
  have h12 : ¬ p true 4 6 := fun t => c507 h h3 h9 _x29 h2 h7 t
  have h13 : ¬ p true 0 4 := fun t => c37 h t h9 _x29 h4 h6 h7
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h18 : ¬ p false 0 1 := fun t => c4881 h h17 h8 t h1
  have h19 : ¬ p true 3 6 := fun t => c6296 h t h16 h15 h9 h17 h6 h4 h1 h2 h3
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c6383 h t h9 h8 h7 h6 h4 h0 h2 h3 _x29)
  have h22 : ¬ p true 0 3 := fun t => c55 h t h9 h21 h7 h6 h4
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c1137 h h0 h22 h13 t h10 h19 h12 h11)
  have h24 : ¬ p true 1 6 := fun t => c377 h h3 h23 h6 h4 _x29 t
  have h25 : ¬ p true 2 4 := fun t => c35 h h23 h9 _x29 h4 t h7
  have h26 : ¬ p true 3 4 := fun t => c51 h h23 h9 h21 t h4 h6
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h28 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  have h29 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h26)
  have h30 : ¬ p false 1 3 := fun t => c232 h h17 h8 t h27 h14 h28
  have h31 : ¬ p false 4 5 := fun t => c640 h h8 h1 h28 t h15 h20
  have h32 : ¬ p false 1 2 := fun t => c246 h h17 h8 h20 h27 t h28
  have h33 : ¬ p false 1 4 := fun t => c212 h h8 h1 h28 t h27 h20
  have h34 : ¬ p false 0 5 := fun t => c636 h t h1 h28 h29 h20 h15
  exact c1336 h h18 h32 h30 h33 h34 h5 _x17 h31
theorem c6385 (_x25 : ¬ p true 0 4) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 0 1 := fun t => c4881 h h5 _x3 t h3
  have h7 : ¬ p false 4 5 := fun t => c680 h h5 _x3 _x12 h2 h1 t
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 h4 h8 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c676 h h5 _x3 _x12 t h1 h10
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c55 h t _x22 _x30 h8 h12 _x33
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c1137 h _x23 h13 _x25 t _x36 _x39 h9 _x42)
  have h15 : ¬ p true 1 6 := fun t => c377 h _x27 h14 h12 _x33 _x29 t
  have h16 : ¬ p true 2 4 := fun t => c35 h h14 _x22 _x29 _x33 t h8
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : ¬ p false 1 3 := fun t => c232 h h5 _x3 t h17 h2 h18
  have h20 : ¬ p false 1 4 := fun t => c240 h h5 _x3 _x12 h2 h17 t
  have h21 : ¬ p false 1 2 := fun t => c236 h h5 _x3 _x12 t h17 h10
  have h22 : ¬ p false 0 5 := fun t => c708 h t h5 h18 _x12 h0 h1
  exact c1336 h h6 h21 h19 h20 h22 h11 _x17 h7
theorem c6386 (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 4 5 := fun t => c640 h _x3 h2 h3 t h1 h0
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 _x38 h5 t
  have h7 : ¬ p true 2 5 := fun t => c37 h _x25 _x22 _x29 _x33 t h5
  have h8 : ¬ p true 1 2 := fun t => c25 h _x25 _x22 t _x33 _x38 h5
  have h9 : ¬ p true 1 6 := fun t => c605 h _x27 _x25 h5 _x38 _x29 t
  exact c1597 h _x23 h8 _x34 h7 h9 _x39 h6 _x42
theorem c6387 (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c6385 h t _x30 _x39 _x42 _x36 _x33 _x3 _x22 _x12 _x23 _x17 _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c6386 h t h2 _x39 _x42 _x33 _x3 _x22 _x23 h1 _x27 _x29)
  have h4 : ¬ p true 1 5 := fun t => c63 h h2 _x22 t h1 _x33 h3
  have h5 : ¬ p true 1 6 := fun t => c257 h _x27 h2 h3 _x33 _x29 t
  have h6 : ¬ p true 0 5 := fun t => c47 h t _x22 _x30 h3 _x33 h1
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  exact c360 h h9 _x3 _x12 h0 h8 h7
theorem c6388 (_x25 : p true 0 4) (_x9 : p false 1 4) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c6386 h t _x25 _x39 _x42 _x33 _x3 _x22 _x23 _x38 _x27 _x29)
  have h2 : ¬ p true 4 6 := fun t => c155 h _x27 _x22 _x29 _x33 h1 t
  have h3 : ¬ p true 1 5 := fun t => c63 h _x25 _x22 t _x38 _x33 h1
  have h4 : ¬ p true 2 5 := fun t => c43 h _x25 _x22 _x29 _x38 t h1
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  exact c848 h h6 _x9 h5 h0 _x12 h7
theorem c6389 (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 1 4 := fun t => c6387 h t _x39 _x42 _x36 _x33 _x3 _x22 _x12 _x23 _x17 _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c6388 h t h4 _x39 _x42 _x33 _x3 _x22 _x12 _x23 h2 _x27 _x29
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c680 h h6 _x3 _x12 h1 h0 t
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 h2 h8 t
  have h10 : ¬ p true 2 5 := fun t => c6383 h h3 _x22 _x3 h8 t _x33 _x23 h2 _x27 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  exact c676 h h6 _x3 _x12 h12 h0 h11
theorem c6390 (_x4 : p false 0 4) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c680 h _x4 _x3 _x12 _x15 _x21 t
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 _x38 h1 t
  have h3 : ¬ p true 2 5 := fun t => c6383 h _x30 _x22 _x3 h1 t _x33 _x23 _x38 _x27 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  exact c676 h _x4 _x3 _x12 h5 _x21 h4
theorem c6391 (_x40 : p true 4 5) (_x16 : ¬ p false 3 4) (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 1 2 := fun t => c25 h h0 _x22 t _x33 h4 _x40
  have h7 : ¬ p true 1 6 := fun t => c605 h h5 h0 _x40 h4 _x29 t
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : ¬ p false 3 6 := fun t => c196 h _x3 h3 h8 _x9 _x20 t
  have h11 : ¬ p false 0 5 := fun t => c356 h t _x3 h1 h8 h9 _x21
  exact c968 h _x1 _x4 h11 _x6 _x8 _x16 _x17 h10
theorem c6392 (_x20 : p false 4 6) (_x14 : p false 2 5) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p false 0 4 := fun t => c6390 h t _x30 _x21 _x15 _x33 _x3 _x22 h3 h2 h1 h0 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h7 : ¬ p false 1 3 := fun t => c224 h _x3 h6 _x15 _x20 h5 t
  have h8 : ¬ p false 0 1 := fun t => c174 h _x3 t h5 _x20 _x15 h3
  have h9 : ¬ p false 3 4 := fun t => c656 h _x3 h6 _x14 _x21 _x20 t
  have h10 : ¬ p true 4 5 := fun t => c6391 h t h9 h8 h7 _x20 h4 h5 _x21 _x33 _x3 _x22 _x17 _x6 _x29
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c678 h t _x3 h3 _x15 _x20 h11
  have h13 : ¬ p false 3 6 := fun t => c652 h _x3 h6 _x14 h11 _x20 t
  exact c968 h h8 h4 h12 _x6 h7 h9 _x17 h13
theorem c6393 (_x41 : p true 4 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p false 0 4 := fun t => c6390 h t _x30 _x21 _x15 _x33 _x3 _x22 h3 h2 h1 h0 _x29
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h8 : ¬ p true 4 5 := fun t => c507 h h0 _x22 _x29 h1 t _x41
  have h9 : ¬ p true 2 4 := fun t => c155 h h0 _x22 _x29 _x33 t _x41
  have h10 : ¬ p true 1 2 := fun t => c145 h h5 _x22 t _x33 _x39 _x41
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h14 : ¬ p false 0 5 := fun t => c114 h t _x3 h3 h13 h6 h11
  have h15 : ¬ p false 3 4 := fun t => c668 h _x3 h7 _x15 _x21 h11 t
  have h16 : ¬ p false 1 3 := fun t => c800 h h6 t h3 _x15 _x21 h11
  have h17 : ¬ p false 3 6 := fun t => c640 h _x3 h7 h12 h11 _x21 t
  exact c5571 h h4 _x17 h6 h14 h16 _x21 h17 _x6 h15 h11 _x15 h13
theorem c6394 (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 0 4 := fun t => c6390 h t _x30 _x21 _x15 _x33 _x3 _x22 h0 h1 h3 h4 _x29
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c6393 h t _x30 _x39 _x21 _x15 _x33 _x3 _x22 _x17 _x6 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c224 h _x3 h2 _x15 h9 h5 t
  have h11 : ¬ p false 2 5 := fun t => c6392 h h9 t _x30 _x21 _x15 _x33 _x3 _x22 _x17 _x6 _x29
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c37 h h7 _x22 _x29 _x33 h12 t
  have h14 : ¬ p true 2 4 := fun t => c43 h h7 _x22 _x29 h3 h12 t
  have h15 : ¬ p true 1 5 := fun t => c287 h h4 _x22 t h12 _x33 _x39
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h19 : ¬ p false 0 5 := fun t => c678 h t _x3 h0 _x15 h9 h16
  have h20 : ¬ p false 3 4 := fun t => c668 h _x3 h2 _x15 _x21 h16 t
  have h21 : ¬ p false 3 6 := fun t => c640 h _x3 h2 h17 h16 _x21 t
  exact c5539 h h19 _x6 h6 h20 h21 h18 h10 _x17 h9 _x21 h17
theorem c6395 (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c6389 h t _x42 _x36 _x33 _x3 _x22 h1 h2 _x17 h5 _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c6394 h t h7 h6 h0 _x33 _x3 _x22 _x17 _x6 _x29)
  have h9 : ¬ p true 4 5 := fun t => c519 h h5 _x22 h8 t h4 h7
  have h10 : ¬ p true 2 4 := fun t => c167 h h5 _x22 h8 t _x33 h7
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : ¬ p false 0 4 := fun t => c680 h t _x3 h1 h0 h6 h11
  have h14 : ¬ p false 3 4 := fun t => c668 h _x3 h3 h0 h6 h11 t
  have h15 : ¬ p false 3 6 := fun t => c640 h _x3 h3 h12 h11 h6 t
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h18 : ¬ p false 0 1 := fun t => c5784 h h5 t h0 h7 h16 h8 _x3 h1 _x29 h4
  have h19 : ¬ p true 1 5 := fun t => c591 h h5 h16 h8 t h4 h7
  have h20 : ¬ p true 1 6 := fun t => c6222 h t h17 _x42 h8 h10 _x36 h9 h16 h19 _x33 h2 h4 h5
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : ¬ p false 0 5 := fun t => c360 h t _x3 h1 h0 h22 h21
  have h24 : ¬ p false 1 3 := fun t => c344 h _x3 h3 h0 h6 h21 t
  exact c968 h h18 h13 h23 _x6 h24 h14 _x17 h15
theorem c6396 (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 1 := fun t => c4881 h h2 _x3 t h1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c1498 h h0 _x28 _x35 _x36 _x25 _x37 _x40 t)
  have h13 : ¬ p false 5 6 := fun t => c680 h h2 _x3 h8 h7 t h11
  have h14 : ¬ p true 0 5 := fun t => c615 h h10 t h9 _x29 _x30 h12
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c6294 h _x3 t _x25 h13 h3 h6 _x33 _x17 _x6 _x29)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  exact c122 h h16 _x3 h4 h15 h5 h6
theorem c6397 (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c6395 h t _x36 _x33 _x3 _x22 _x17 _x6 _x29)
  have h2 : ¬ p true 2 5 := fun t => c275 h h0 _x22 _x29 _x33 t h1
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 1 2 := fun t => c263 h h0 _x22 t _x33 h4 h1
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c587 h h0 t _x30 _x29 h4 h1
  have h10 : ¬ p true 3 4 := fun t => c515 h h0 _x22 _x30 t h4 h1
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h12 : ¬ p false 0 1 := fun t => c4881 h h11 _x3 t h8
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c6396 h t h10 h9 _x30 h5 h2 _x36 _x33 _x3 _x17 _x6 _x29)
  have h14 : ¬ p true 4 6 := fun t => c507 h h0 _x22 _x29 h4 h13 t
  have h15 : ¬ p false 1 4 := fun t => c6291 h _x36 h13 h10 t h9 h2 h5 h1 _x22 h7 h4 h0 _x29
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c6293 h h13 h15 h11 t h12 h3 _x33 h8 _x17 h0 _x29)
  exact c676 h h11 _x3 h6 h3 h17 h16
theorem c6398 (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 _x38 _x40 t
  have h4 : ¬ p true 3 4 := fun t => c503 h _x27 _x22 _x29 t _x40 _x42
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c1500 h _x23 _x28 _x35 _x36 t _x30 h4 h3)
  have h7 : ¬ p false 3 6 := fun t => c196 h _x3 h2 h1 h0 h5 t
  have h8 : ¬ p true 3 6 := fun t => c513 h h6 _x22 _x29 t _x42 _x40
  exact c18 h h7 h8
theorem c6399 (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 0 5 := fun t => c114 h t _x3 _x12 h1 h0 h2
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : ¬ p true 4 6 := fun t => c509 h _x25 _x22 _x29 _x38 _x42 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c1497 h _x23 _x28 _x35 _x36 _x30 t _x40 h7)
  have h10 : ¬ p false 3 6 := fun t => c196 h _x3 h6 h1 h0 h8 t
  have h11 : ¬ p true 1 6 := fun t => c547 h _x25 _x22 t _x42 _x38 h9
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c220 h _x3 h6 h5 h12 h0 t
  exact c5692 h h8 h5 h2 h13 h3 h4 h12 h10 h0 _x3 h1 _x12
theorem c6400 (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c6395 h t _x36 _x33 _x3 _x22 _x17 _x6 _x29)
  have h5 : ¬ p true 2 5 := fun t => c275 h h3 _x22 _x29 _x33 t h4
  have h6 : ¬ p true 1 2 := fun t => c263 h h3 _x22 t _x33 h2 h4
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c6397 h t _x36 _x33 _x3 _x22 _x17 _x6 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p true 4 5 := fun t => c6398 h t h8 h6 h5 h4 _x36 _x3 _x22 h1 h2 h3 _x29
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c114 h t _x3 h0 h7 h9 h11
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c6399 h t h10 h8 h6 h5 h4 _x36 _x3 _x22 h0 h1 h2 _x29
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c1501 h h1 h6 h5 _x36 h14 h8 t h10)
  exact c6275 h h13 h10 h8 h15 h14 h5 h6 h4 _x22 _x33 h1 _x29
theorem c6401 (_x9 : p false 1 4) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c118 h _x5 _x3 _x12 t _x9 _x10
  have h1 : ¬ p false 3 4 := fun t => c100 h _x3 _x2 _x14 _x10 _x9 t
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c159 h _x27 _x22 _x29 h3 h2 _x36
theorem c6402 (_x42 : p true 5 6) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c291 h _x27 _x22 t _x38 _x33 _x36
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c279 h _x27 _x22 _x29 _x38 t _x36
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p true 1 2 := fun t => c263 h _x27 _x22 t _x33 _x38 _x42
  have h5 : ¬ p true 0 5 := fun t => c277 h t _x22 _x29 _x33 _x36 _x42
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h8 : ¬ p false 1 4 := fun t => c6401 h t h7 h1 h3 _x36 _x3 _x22 _x12 _x2 _x27 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c801 h h9 _x29 _x33 _x36 _x42 t
  have h11 : ¬ p true 3 4 := fun t => c515 h _x27 _x22 h9 t _x38 _x42
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  exact c80 h _x3 _x2 h6 h1 h12 h13
theorem c6403 (_x30 : p true 1 4) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c6400 h t _x33 _x3 _x22 _x17 _x6 _x29)
  have h6 : ¬ p true 5 6 := fun t => c6402 h t h5 _x33 _x3 _x22 h4 h3 h1 h0 _x29
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c279 h h0 _x22 _x29 h1 t h5
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p true 0 4 := fun t => c253 h h0 t _x30 _x29 _x33 h5
  have h11 : ¬ p true 3 4 := fun t => c171 h h0 _x22 _x30 t _x33 h5
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : ¬ p false 0 1 := fun t => c4881 h h12 _x3 t h3
  have h15 : ¬ p false 4 6 := fun t => c676 h h12 _x3 h4 h9 h7 t
  have h16 : ¬ p false 3 6 := fun t => c654 h h12 h3 h9 h7 t h13
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : ¬ p false 4 5 := fun t => c6209 h h13 h12 h16 _x3 t h15 h7 h14 h9 _x33 h3 h1 _x6
  have h19 : ¬ p true 4 5 := fun t => c507 h h0 _x22 _x29 h1 t h17
  exact c19 h h18 h19
theorem c6404 (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c6400 h t _x33 _x3 _x22 _x17 _x6 _x29)
  have h6 : ¬ p true 2 5 := fun t => c279 h h4 _x22 _x29 h3 t h5
  have h7 : ¬ p true 1 5 := fun t => c291 h h4 _x22 t h3 _x33 h5
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h10 : ¬ p true 5 6 := fun t => c6402 h t h5 _x33 _x3 _x22 h0 h2 h3 h4 _x29
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 1 4 := fun t => c6403 h t _x33 _x3 _x22 _x17 _x6 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c120 h t _x3 h0 h8 h9 h13
  have h15 : ¬ p false 3 4 := fun t => c100 h _x3 h2 h8 h9 h13 t
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : ¬ p true 4 5 := fun t => c725 h h4 h16 t h3 _x33 h5
  have h19 : ¬ p true 4 6 := fun t => c157 h h16 _x22 _x29 _x33 h5 t
  have h20 : ¬ p true 1 2 := fun t => c259 h h4 h16 h17 _x29 t h5
  have h21 : ¬ p true 1 6 := fun t => c179 h h16 _x22 t h5 _x33 h17
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h24 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h20)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h26 : ¬ p false 0 1 := fun t => c54 h _x3 t h13 h22 h8 h0
  exact c5517 h h25 h13 h9 h15 h22 h23 h26 h11 h5 _x22 h24 h0 _x29
theorem c6405 (_x20 : p false 4 6) (_x7 : p false 1 2) (_x25 : p true 0 4) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h1 : ¬ p false 0 5 := fun t => c114 h t _x3 h0 _x7 _x9 _x19
  have h2 : ¬ p false 0 1 := fun t => c54 h _x3 t _x9 _x19 _x14 h0
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 1 3 := fun t => c104 h _x3 h4 _x14 _x19 _x9 t
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 3 6 := fun t => c196 h _x3 h4 _x7 _x9 _x20 t
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c968 h h2 t h1 _x6 h5 _x16 _x17 h7)
  have h9 : ¬ p false 1 5 := fun t => c120 h h8 _x3 h0 _x14 t _x9
  have h10 : ¬ p false 5 6 := fun t => c676 h h8 _x3 h0 _x14 t _x20
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  exact c595 h h6 _x25 _x37 _x29 h11 h12
theorem c6406 (_x25 : p true 0 4) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 2 5 := fun t => c279 h h1 _x22 _x29 h2 t _x36
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c54 h _x3 t _x9 _x19 h4 h0
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c104 h _x3 h7 h4 _x19 _x9 t
  have h9 : ¬ p true 1 2 := fun t => c259 h h1 _x25 _x37 _x29 t _x36
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c114 h t _x3 h0 h10 _x9 _x19
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p false 4 6 := fun t => c6405 h t h10 _x25 _x19 _x16 _x37 h4 _x9 _x3 _x17 _x6 _x29
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c509 h _x25 _x22 _x29 h2 t h14
  have h16 : ¬ p true 1 5 := fun t => c611 h h1 h12 t _x29 _x37 h14
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : ¬ p false 3 6 := fun t => c752 h _x9 h10 h0 t h17 _x19
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c5514 h t h8 h11 _x17 _x9 h19 _x16 _x19 h5 h17 h10)
  exact c120 h h20 _x3 h0 h4 h18 _x9
theorem c6407 (_x40 : ¬ p true 4 5) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 5 := fun t => c279 h h0 _x22 _x29 h1 t _x36
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p false 1 3 := fun t => c104 h _x3 h8 h3 h9 h4 t
  have h11 : ¬ p false 0 1 := fun t => c54 h _x3 t h4 h9 h3 h6
  have h12 : ¬ p true 0 4 := fun t => c6406 h t h9 _x16 _x37 _x36 h4 _x3 _x22 _x17 _x6 _x29
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c120 h h13 _x3 h6 h3 t h4
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c527 h h0 _x22 h15 h1 _x37 t
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c1509 h h7 t h5 h2 h12 _x30 _x40 h16)
  have h19 : ¬ p false 3 6 := fun t => c652 h _x3 h8 h3 h9 h17 t
  have h20 : ¬ p false 5 6 := fun t => c676 h h13 _x3 h6 h3 t h17
  have h21 : ¬ p true 0 5 := fun t => c379 h h0 t h1 _x29 h18 _x36
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h23 : ¬ p false 1 2 := fun t => c114 h h22 _x3 h6 t h4 h9
  have h24 : ¬ p false 2 6 := fun t => c678 h h22 _x3 h6 t h17 h9
  exact c1380 h h11 h23 h10 h14 _x6 h24 h19 h20
theorem c6408 (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 2 4 := fun t => c159 h h0 _x22 _x29 _x37 t _x36
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 2 5 := fun t => c279 h h0 _x22 _x29 h3 t _x36
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h8 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c6407 h t _x16 _x37 _x36 _x30 _x3 _x22 _x17 _x6 _x29)
  have h11 : ¬ p true 4 6 := fun t => c507 h h0 _x22 _x29 h3 h10 t
  have h12 : ¬ p true 5 6 := fun t => c503 h h0 _x22 _x29 _x37 h10 t
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : ¬ p false 1 3 := fun t => c796 h h6 t h7 h5 h14 h13
  have h16 : ¬ p false 0 1 := fun t => c404 h h9 t h6 h13 h14 h5
  have h17 : ¬ p false 0 4 := fun t => c676 h t _x3 h7 h5 h14 h13
  have h18 : ¬ p false 0 5 := fun t => c672 h t _x3 h7 h2 h13 h14
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c968 h h16 h17 h18 _x6 h15 _x16 _x17 t)
  have h21 : ¬ p true 1 6 := fun t => c605 h h0 h19 h10 h3 _x29 t
  have h22 : ¬ p false 1 6 := fun t => c212 h _x3 h9 h2 h6 t h20
  exact c11 h h22 h21
theorem c6409 (_x37 : p true 3 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 5 := fun t => c279 h h0 _x22 _x29 h1 t _x36
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c6408 h t _x37 _x36 _x30 _x3 _x22 _x17 _x6 _x29)
  have h10 : ¬ p false 1 5 := fun t => c100 h _x3 h8 h3 t h4 h9
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c527 h h0 _x22 h11 h1 _x37 t
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c656 h _x3 h8 h3 t h13 h9
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c503 h h0 _x22 _x29 _x37 t h15
  have h17 : ¬ p true 0 4 := fun t => c595 h h0 t _x37 _x29 h11 h15
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c1509 h h7 t h5 h2 h17 _x30 h16 h12)
  have h20 : ¬ p false 1 3 := fun t => c104 h _x3 h8 h3 h18 h4 t
  have h21 : ¬ p false 0 1 := fun t => c54 h _x3 t h4 h18 h3 h6
  have h22 : ¬ p false 3 6 := fun t => c652 h _x3 h8 h3 h18 h13 t
  have h23 : ¬ p true 0 5 := fun t => c379 h h0 t h1 _x29 h19 _x36
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h25 : ¬ p false 1 2 := fun t => c114 h h24 _x3 h6 t h4 h18
  have h26 : ¬ p false 2 6 := fun t => c678 h h24 _x3 h6 t h13 h18
  exact c1380 h h21 h25 h20 h10 _x6 h26 h22 h14
theorem c6410 (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x19 : p false 4 5) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 _x14 t _x20 _x16
  have h1 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 _x14 _x19 _x20 t
  have h2 : ¬ p false 2 6 := fun t => c678 h _x5 _x3 _x12 t _x20 _x19
  exact c1380 h _x1 _x7 _x8 _x10 _x6 h2 h1 h0
theorem c6411 (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1378 h _x1 _x7 _x8 _x10 _x6 t _x20 _x21)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1379 h _x1 _x7 _x8 _x10 _x6 t _x20 _x21)
  exact c720 h _x5 _x4 _x16 h0 h1 _x14
theorem c6412 (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 0 1 := fun t => c54 h _x3 t h0 h3 h2 h1
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c104 h _x3 h6 h2 h3 h0 t
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 1 5 := fun t => c100 h _x3 h6 h2 t h0 h8
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c1511 h h5 t _x33 _x35 _x25 _x30 _x37 _x40)
  have h14 : ¬ p true 0 5 := fun t => c379 h h11 t h10 _x29 h13 _x36
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 1 2 := fun t => c114 h h15 _x3 h1 t h0 h3
  have h17 : ¬ p false 4 6 := fun t => c6410 h t h16 h15 h4 h7 h3 h9 h8 h2 _x3 h1 h6 _x6
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c6411 h t h17 h16 h15 h12 h4 h7 h9 h8 h2 _x6)
  have h19 : ¬ p false 2 6 := fun t => c680 h h12 _x3 h1 t h18 h3
  have h20 : ¬ p false 3 6 := fun t => c632 h h12 h6 h1 t h18 h3
  exact c1381 h h4 h16 h7 h9 _x6 h19 h20 h17
end A5.SevenCert
